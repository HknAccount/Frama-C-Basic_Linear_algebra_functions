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
