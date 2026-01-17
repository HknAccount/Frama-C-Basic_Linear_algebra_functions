/*
$ frama-c -wp -wp-model real norm_Two_Array_Functional_Contracts.c
[kernel] Parsing norm_Two_Array_Functional_Contracts.c (with preprocessing)
[kernel:annot:missing-spec] FRAMAC_SHARE/libc/math.h:1263: Warning:
  Neither code nor explicit exits and terminates for function sqrt,
   generating default clauses. See -generated-spec-* options for more info
[wp] Warning: Missing RTE guards
[wp] 21 goals scheduled
[wp] Proved goals:   21 / 21
  Qed:              18 (3ms-0.88ms-11ms)
  Alt-Ergo 2.5.4:    3 (18ms-31ms)
*/

#include <math.h>

/*@
  axiomatic Sum_sqr_array {
    logic real sqr(float x) = x*x;  

    logic real sum_sqr(float* array, integer begin, integer end) reads array[begin .. (end-1)];  

    axiom empty_abs:
      \forall float* a, integer b, e; b >= e ==> sum_sqr(a, b, e) == 0.00; 

    axiom range_abs:
      \forall float* a, integer b, integer e; b < e ==> sum_sqr(a, b, e) == sum_sqr(a, b, e-1) + sqr(a[e-1]);

    axiom sqrt_spec:
      \forall real x; x >= 0 ==> \sqrt(x) >= 0;  
  }
*/

/*@
  requires len > 0;  // The array length must be greater than zero.
  requires \valid(a + (0 .. len - 1));  // The array must be valid for the given range.
  requires \forall integer i; 0 <= i < len ==> \is_finite((double)a[i]);  // Ensure all elements are finite.
  ensures \result >= 0;  // The result of the function will be non-negative.
  ensures \result == \sqrt(sum_sqr(a, 0, len));  // The result is the square root of the sum of squares of the array elements.
  assigns \nothing;  // The function does not modify any variable.

*/
float sumArray(float *a, int len) {
  float res = 0;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant res == sum_sqr(a, 0, i);  // Invariant expressing that `res` holds the sum of squares from the array up to index i
    loop invariant res >= 0;  // `res` is non-negative
    loop assigns i, res;
    loop variant len - i;
  */
  for (int i = 0; i < len; i++) {
    res += a[i] * a[i]; 
  }


  return sqrt(res); 
}
