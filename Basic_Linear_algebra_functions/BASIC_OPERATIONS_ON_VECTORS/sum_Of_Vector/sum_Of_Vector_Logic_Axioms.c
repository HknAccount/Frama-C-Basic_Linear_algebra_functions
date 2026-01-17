#include <stdio.h>
/*@
  axiomatic Sum_of_arrays{
 type vector;
 
 logic int vect_sz(vector v);
 logic vector vect_from_array(float* x, integer len);
 logic real get_i(vector v, integer i);
 logic vector vect_add(vector x, vector y, integer len);

 axiom v_sz:  \forall float* a, integer len; vect_sz(vect_from_array(a, len)) == len;
 

 
 axiom get: \forall float* x, integer l, integer i;
             0 <= i < l ==> get_i(vect_from_array(x, l), i) == x[i];

 
 axiom ax_add: \forall vector x, vector y, integer i, integer len;
             (0 <= i < len && vect_sz(x) == len && vect_sz(y) == len)
              ==> (
                     vect_sz(vect_add(x,y,len)) == len &&
                     get_i(vect_add(x,y,len),i) == get_i(x,i) + get_i(y,i)
);


 predicate vect_equal (vector v1, vector v2, integer len) =
       vect_sz(v1) == len && vect_sz(v2) == len &&
       \forall integer i,integer len ;
       0 <= i < len ==> get_i(v1, i) == get_i(v2,i);


 predicate vect_equal2 (vector v1, vector v2) =
       \let len = vect_sz(v1);
       vect_sz(v2) == len &&
       \forall integer i; 0 <= i < len ==> get_i(v1, i) == get_i(v2,i);
 
logic vector sum_of_two_arrays(float* x,float* y, integer begin, integer end)
reads x[begin .. (end-1)],y[begin .. (end-1)]; 

axiom empty_arr:
      \forall float* x,float* y,float* result, integer b, e; b >= e ==> sum_of_two_arrays(x,y, b, e) == 0.00;
   
   

 
   }
*/

/*
 



    axiom empty_arr:
      \forall float* x,float* y,float* result, integer b, e; b >= e ==> sum_of_two_arrays(x,y, b, e) == 0.00;
 axiom range_arr:
      \forall float* a, integer b, e; b < e ==> sum_of_two_arrays(a, b, e) ==  array_add(x[e-1],y[e-1],z[e-1]);
 }
*/

/*
    requires \valid(a + (0 .. len - 1));
    requires \valid(b + (0 .. len - 1));
    requires \valid(result + (0 .. len - 1));
    requires \separated(a + (0 .. len - 1),b + (0 .. len - 1),result + (0 .. len - 1));
    requires len > 0;

    ensures \forall integer i; 0 <= i < len ==> result[i] == a[i] + b[i];
    ensures vect_from_array(result) == vect_add (vect_from_array(a),vect_from_array(b), len);
    assigns result[0 .. len - 1];
*/
void sum_of_vector(float *a, float *b, float *result, size_t len) {
   size_t i = 0;
    /*@
        loop invariant 0 <= i <= len;
        loop invariant \forall integer j; 0 <= j < i ==> result[j] == a[j] + b[j];
        loop assigns i, result[0 .. len - 1];
        loop variant len - i;
    */
    for (i = 0; i < len; i++) {
        result[i] = a[i] + b[i];
    }
}
