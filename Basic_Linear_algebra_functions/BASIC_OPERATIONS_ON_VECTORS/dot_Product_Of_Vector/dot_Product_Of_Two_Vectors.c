/*@
  axiomatic Dot_product_array {

    logic real Dot_product(float* array,float* arrayTwo, integer begin, integer end) reads array[begin .. (end-1)],arrayTwo[begin .. (end-1)];  
	
    axiom empty_abs:
      \forall float* a,float* a2, integer b, e; b >= e ==> Dot_product(a,a2, b, e) == 0.00;

    axiom range_abs:
      \forall float* a,float* a2, integer b, e; b < e ==> Dot_product(a,a2, b, e) == Dot_product(a,a2, b, e-1) + ((a[e-1])*(a2[e-1]));
 }
*/

/*@
  requires len > 0; 
  requires \valid(a + (0 .. len - 1)) && \valid(a2 + (0 .. len - 1)); 
  ensures \result == Dot_product(a,a2, 0, len); 
  assigns \nothing; 
*/

float sumArray(float *a,float *a2, int len) {
  float res = 0;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant res == Dot_product(a,a2, 0, i);
    loop assigns i, res;
    loop variant len - i;
  */
  for (int i = 0; i < len; i++) {
    res += (a[i])*(a2[i]);
  }

  return res;
}
