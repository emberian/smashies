// SPDX-License-Identifier: AGPL-3.0-only
// Optional local WebAssembly arithmetic for the browser, never in the guest.
// Inputs are canonical residues. The caller has checked all dimensions.
#include <wasm_simd128.h>
#include <stdint.h>
#define API(name) __attribute__((export_name(#name)))
typedef uint32_t word;
typedef uint64_t wide;

// Four products fit in 64 bits, even at the largest possible residue.
_Static_assert(P_LS <= 2147483648ULL, "lazy four bound");
#define PRODUCT(i) do { \
  v128_t a=wasm_v128_load32_splat(key+j+i), b=wasm_v128_load(rhs-j-i); \
  ab=wasm_i64x2_add(ab,wasm_u64x2_extmul_low_u32x4(a,b)); \
  cd=wasm_i64x2_add(cd,wasm_u64x2_extmul_high_u32x4(a,b)); \
} while (0)

// Split at 31 bits every four products. Delay multiplying the high limbs
// by 2^31 mod P until the end. At most 2048 groups per coefficient, so
// low < 2^42, high < 2^44 and the folded sum fits in 53 bits.
static inline void dot4(const word *key,const word *rhs,word *out,
                        unsigned width,unsigned begin,unsigned end) {
  const v128_t mask=wasm_i64x2_splat(0x7fffffff), zero=wasm_i64x2_splat(0);
  v128_t l0=zero,l1=zero,h0=zero,h1=zero;
  for (unsigned i=0;i<width;i+=256,key+=256,rhs+=512) {
    if (i>=begin && i<end) continue;
    for (unsigned j=0;j<32;j+=4) {
      v128_t ab=zero,cd=zero;
      PRODUCT(0); PRODUCT(1); PRODUCT(2); PRODUCT(3);
      l0=wasm_i64x2_add(l0,wasm_v128_and(ab,mask));
      l1=wasm_i64x2_add(l1,wasm_v128_and(cd,mask));
      h0=wasm_i64x2_add(h0,wasm_u64x2_shr(ab,31));
      h1=wasm_i64x2_add(h1,wasm_u64x2_shr(cd,31));
    }
  }
  const wide fold=2147483648ULL-P_LS;
  #define REDUCE(l,h,i) ((wasm_u64x2_extract_lane(l,i)+fold*wasm_u64x2_extract_lane(h,i))%P_LS)
  out[0]=REDUCE(l0,h0,0); out[1]=REDUCE(l0,h0,1);
  out[2]=REDUCE(l1,h1,0); out[3]=REDUCE(l1,h1,1);
}

API(matrix) void matrix(const word *key,const word *rhs,word *out,
                        unsigned rows,unsigned width,unsigned begin,unsigned end) {
  for (unsigned r=0;r<rows;r++,key+=width,out+=256)
    for (unsigned s=0;s<256;s+=32)
      for (unsigned k=0;k<32;k+=4)
        dot4(key+s,rhs+2*s+32+k,out+s+k,width,begin,end);
}

// Each bit masks two vectors of eight signed weights. The last two
// weights are padding. Accumulators are bounded by 128 * 127.
API(fold14) void fold14(const word *words,const int8_t *weights,
                        int16_t *out,unsigned scheduled) {
  v128_t a[128],b[128];
  for (unsigned j=0;j<scheduled;j++,weights+=14) {
    a[j]=wasm_i16x8_load8x8(weights);
    b[j]=wasm_i16x8_load8x8(weights+8);
  }
  for (unsigned i=0;i<32768;i++,out+=14) {
    v128_t x=wasm_i16x8_splat(0), y=x;
    for (unsigned start=0;start<scheduled;start+=32) {
      word bits=words[(start/32)*32768+i];
      unsigned end=start+32<scheduled ? start+32 : scheduled;
      for (unsigned j=start;j<end;j++,bits>>=1) {
        v128_t mask=wasm_i16x8_splat(-(int)(bits&1));
        x=wasm_i16x8_add(x,wasm_v128_and(mask,a[j]));
        y=wasm_i16x8_add(y,wasm_v128_and(mask,b[j]));
      }
    }
    wasm_v128_store(out,x);
    wasm_v128_store(out+8,y);
  }
}

// Count positives and negatives separately, with a fixed word schedule.
API(project) void project(const word *columns,const word *matrix,int32_t *out,
                          unsigned scheduled,unsigned rows) {
  for (unsigned j=0;j<scheduled;j++,columns+=1024)
    for (unsigned r=0;r<rows;r++) {
      const word *row=matrix+2048*r;
      int sum=0;
      for (unsigned i=0;i<1024;i++)
        sum+=__builtin_popcount(columns[i]&row[2*i])-__builtin_popcount(columns[i]&row[2*i+1]);
      *out++=sum;
    }
}

// Four independent SHA-256(seed32 || counterLE32) blocks per pass.
// IV and round constants come from bytes.js.
typedef word words4 __attribute__((vector_size(16)));
#define ROT(x,n) (((x)>>(n))|((x)<<(32-(n))))
API(counters) void counters(const word *seed,const word *iv,const word *rounds,
                            word start,word count,word *out) {
  words4 w[64],initial[8];
  for (unsigned i=0;i<8;i++) {
    initial[i]=(words4)wasm_i32x4_splat(iv[i]);
    w[i]=(words4)wasm_i32x4_splat(__builtin_bswap32(seed[i]));
  }
  w[9]=(words4)wasm_i32x4_splat(0x80000000);
  for (unsigned i=10;i<15;i++) w[i]=(words4){0};
  w[15]=(words4)wasm_i32x4_splat(288);
  for (word k=0;k<count;k+=4,start+=4,out+=32) {
    for (word i=0;i<4;i++) w[8][i]=__builtin_bswap32(start+i);
    for (word i=16;i<64;i++) {
      words4 a=w[i-15],b=w[i-2];
      w[i]=w[i-16]+(ROT(a,7)^ROT(a,18)^(a>>3))+w[i-7]+(ROT(b,17)^ROT(b,19)^(b>>10));
    }
    words4 a=initial[0],b=initial[1],c=initial[2],d=initial[3],
          e=initial[4],f=initial[5],g=initial[6],h=initial[7];
    for (word i=0;i<64;i++) {
      words4 t=h+(ROT(e,6)^ROT(e,11)^ROT(e,25))+((e&f)^(~e&g))+rounds[i]+w[i];
      words4 v=(ROT(a,2)^ROT(a,13)^ROT(a,22))+((a&b)^(a&c)^(b&c));
      h=g;g=f;f=e;e=d+t;d=c;c=b;b=a;a=t+v;
    }
    words4 result[8]={a,b,c,d,e,f,g,h};
    for (word i=0;i<8;i++) {
      words4 x=initial[i]+result[i];
      for (word j=0;j<4;j++) out[j*8+i]=__builtin_bswap32(x[j]);
    }
  }
}

// Forward transform and both halves of the cyclic window. Slots remain
// in natural order. Skip only the caller's public padding interval.
static inline word times(word x,word y) {return (wide)x*y%P_LS;}
API(transform) void transform(const int32_t *in,word *rhs,const word *twist,
  const word *roots,const word *zetas,unsigned width,unsigned begin,unsigned end) {
  const unsigned reverse[8]={0,4,2,6,1,5,3,7};
  word a[256];
  for (unsigned r=0;r<width;r+=256,in+=256,rhs+=512) {
    if (r>=begin && r<end) continue;
    for (unsigned i=0;i<8;i++) for (unsigned j=0;j<32;j++) {
      int32_t x=in[i*32+j];
      a[reverse[i]*32+j]=times(x+((x>>31)&P_LS),twist[i]);
    }
    for (unsigned half=1;half<8;half*=2) {
      for (unsigned i=0;i<8;i+=2*half) for (unsigned j=0;j<half;j++) {
        word w=roots[j*4/half];
        for (unsigned k=(i+j)*32;k<(i+j+1)*32;k++) {
          word x=a[k],y=times(a[k+half*32],w);
          word p=x+y, m=x+P_LS-y;
          a[k]=p-(p>=P_LS?P_LS:0);
          a[k+half*32]=m-(m>=P_LS?P_LS:0);
        }
      }
    }
    for (unsigned i=0;i<8;i++) for (unsigned j=0;j<32;j++) {
      rhs[64*i+j]=times(a[32*i+j],zetas[i]);
      rhs[64*i+32+j]=a[32*i+j];
    }
  }
}

// Dot tiles for the first five sumcheck variables. Each dot has
// 1024 terms bounded by 28,903,295^2, well inside signed int64.
API(tiles) void tiles(const int32_t *x,const int32_t *y,int64_t *out) {
  for (unsigned i=0;i<1024;i++) out[i]=0;
  for (unsigned k=0;k<32768;k+=32)
    for (unsigned i=0;i<32;i++)
      for (unsigned j=0;j<32;j++) out[32*i+j]+=(int64_t)x[k+i]*y[k+j];
}

// Each Fp3 basis coordinate is split at bit 31. Even the larger
// partial sum has magnitude <= 32 * 28903295 * (2^31-1) < 2^61.
API(collapse) void collapse(const int32_t *xs,const wide *basis,wide *out) {
  const wide p=(1ULL<<61)-1;
  for (unsigned i=0;i<32768;i+=32) for (unsigned j=0;j<3;j++) {
    int64_t lo=0,hi=0;
    for (unsigned k=0;k<32;k++) {
      int64_t v=xs[i+k],b=basis[3*k+j];
      lo+=v*(b&0x7fffffff);
      hi+=v*(b>>31);
    }
    // 2^61 = 1 mod p. The biased value is positive and below 4p.
    wide t=2*p+lo+((wide)(hi&0x3fffffff)<<31)+(hi>>30);
    *out++=t%p;
  }
}

API(stripes) int stripes(const int16_t *z,int8_t *out,unsigned bound) {
  unsigned bad=0;
  for (unsigned i=0;i<32768;i++) for (unsigned k=0;k<14;k++) {
    int x=*z++;
    bad|=(unsigned)(x+(int)bound)>2*bound;
    // Add the balanced-digit offset 7*(1+15+225+3375).
    unsigned v=(unsigned)(x+25312);
    for (unsigned j=0;j<4;j++,v/=15) out[4*(k*32768+i)+j]=(int)(v%15)-7;
  }
  return bad;
}
