/*
$ frama-c -wp -wp-model real norm_Infinity_Array_Functional_Contracts.c
[kernel] Parsing norm_Infinity_Array_Functional_Contracts.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 11 goals scheduled
[wp] Proved goals:   13 / 13
  Terminating:       1
  Unreachable:       1
  Qed:               9 (3ms-3ms-30ms)
  Alt-Ergo 2.5.4:    2 (12ms-65ms)
*/


#include <math.h>

/*@
  axiomatic Max_abs_array {
    logic real abs_val(float x) = x >= 0 ? x : -x;

    logic real max_abs(float* array, integer begin, integer end) reads array[begin .. (end-1)];  

    axiom empty_abs:
      \forall float* a, integer b, e; b >= e ==> max_abs(a, b, e) == 0.00;

    axiom range_abs:
      \forall float* a, integer b, integer e; b < e ==> max_abs(a, b, e) == 
        (max_abs(a, b, e-1) >= abs_val(a[e-1]) ? max_abs(a, b, e-1) : abs_val(a[e-1]));
  }
*/

/*@
  requires len > 0;  // The array length must be greater than zero.
  requires \valid(a + (0 .. len - 1));  // The array must be valid for the given range.
  requires \forall integer i; 0 <= i < len ==> \is_finite((double)a[i]);  // Ensure all elements are finite.
  ensures \result >= 0;  // The result of the function will be non-negative.
  ensures \result == max_abs(a, 0, len);  // The result is the maximum absolute value in the array.
  assigns \nothing;  // The function does not modify any variable.
*/
float normInfinity(float *a, int len) {
  float max_val = 0;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant max_val == max_abs(a, 0, i);  // Invariant expressing that `max_val` holds the max absolute value from the array up to index i
    loop invariant max_val >= 0;  // `max_val` is non-negative
    loop assigns i, max_val;
    loop variant len - i;
  */
  for (int i = 0; i < len; i++) {
    float abs_val = fabs(a[i]);
    if (abs_val > max_val) {
      max_val = abs_val;
    }
  }

  return max_val; 
}
