#include <stdio.h>
#include <math.h>

/*@ axiomatic Norm1Spec {
	 logic real abs(real x) = (x < 0.00) ? -x : x;  // the logic is used to convert non-negative number into positive number (THESE ARE LOGICAL DEFINITIONS WITH DEFINITIIONS ='=' SIGN. )
	 logic real norm1def (real x, real y) = abs(x) + abs(y);
	 
	 
	 lemma prop_positive: \forall real x,y,l; norm1def(x, y) >= 0;
	 
	 lemma prop_definite: \forall real x,y,l; norm1def(0, 0) == 0;
	 
	 lemma prop_scalar: \forall real x,y,l; norm1def(l*x, l*y) == abs(l) * norm1def(x,y); 
	 lemma prop_triangular: \forall real x,y,m,n;norm1def(m+x, n+y) <= norm1def(m, n) +norm1def(x, y);
}
*/

//THE ABOVE SECTION IS FOR (II) ASCL logic function with explicit

/*
/* 
  ensures \result == abs(x);
  assigns \nothing;
  */
float abs(float x) {
	return (x>0)?x:-x;
	}

/*
  ensures \result >= 0;
  ensures \result  == abs(a) + abs(b);
  ensures ((a==0 && b==0) <==> (\result == 0));
  assigns \nothing;
*/

 float norm1(float a, float b) {
    return abs(a) + abs(b);
}


/*
  requires \valid(r1) && \valid(r2);
  requires lambda >= 0;
  ensures *r1 == *r2;
  assigns *r1, *r2;
@*/

 void norm_one_check(float a, float b, float lambda, float* r1, float* r2) {
    *r1 = lambda * norm1(a, b);
    *r2 = norm1(lambda * a, lambda * b);


}

/*
  requires \valid(r1) && \valid(r2);
  ensures *r2 <= *r1;
  assigns *r1, *r2;
@*/


 void norm_one_check_triangle(float a, float b, float c,float d, float* r1, float* r2) {
    *r1 =  norm1(a, b) + norm1(c, d);
    *r2 = norm1(a+c, b+d);
}

int main() {
    // Initialize variables
    float r1 = 0.0, r2 = 0.0;

    // function call
    norm_one_check_triangle(4, 3, 8, 7, &r1, &r2);

    return 0;
}
