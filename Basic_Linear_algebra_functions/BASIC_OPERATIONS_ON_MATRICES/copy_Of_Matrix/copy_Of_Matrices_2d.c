#include <stdio.h>
#include <stdlib.h>
#include <assert.h>


/* frama-c -wp -wp-rte copy_Of_Matrices_2d.c
[kernel] Parsing copy_Of_Matrices_2d.c (with preprocessing)
[rte:annot] annotating function copy2d
[wp] 28 goals scheduled
[wp] Proved goals:   30 / 30
  Terminating:       1
  Unreachable:       1
  Qed:              15 (3ms-6ms-18ms)
  Alt-Ergo 2.6.2:   13 (15ms-34ms-133ms)
  */

/*@
  predicate Sep2d(int **a, int n, int m) =
  \forall integer i1, i2, j1, j2; 
    0<=i1<n && 0<=i2<n && 0<=j1<m && 0<=j2<m && (i1!=i2 || j1!=j2) ==>
      \separated(a[i1]+j1, a[i2]+j2);

  predicate EqualRange(int *a, integer n, int *b) =
  \forall integer i; 0<=i<n ==> a[i] == b[i];

  predicate EqualRange2d(int **a, integer n, integer m, int **b) =
  \forall integer i; 0<=i<n ==> EqualRange(a[i], m, b[i]);

  predicate Valid2d(int **a, integer n, integer m) =
  \valid(a + (0..n-1)) && \valid(a[0..n-1] + (0..m-1));
 */

/*@ requires n>=0 && m>=0;
  @ requires Valid2d(a, n, m);
  @ requires Valid2d(b, n, m);
  @ requires Sep2d(a, n, m);
  @ requires \forall integer i1, i2, j1, j2; 0<=i1<n && 0<=i2<n && 0<=j1<m && 0<=j2<m ==>
  @   \separated(a[i1]+j1, b[i2]+j2, &n, &m);
  @ assigns a[0..n-1][0..m-1];
  @ ensures EqualRange2d(a, n, m, b);
  @*/
void copy2d(int **a, int n, int m, int **b) {
  /*@ loop invariant i1: 0<=i<=n;
    @ loop invariant i2: EqualRange2d(a, i, m, b);
    @ loop assigns i, a[0..n-1][0..m-1];
    @ loop variant n - i;
    @*/
  for (int i=0; i<n; i++) {
    /*@ loop invariant 0<=j<=m;
      @ loop invariant z1: EqualRange2d(a, i, m, b);
      @ loop invariant z2: EqualRange(a[i], j, b[i]);
      @ loop assigns j, a[i][0..m-1];
      @ loop variant m - j;
      @*/
    for (int j=0; j<m; j++) {
      a[i][j] = b[i][j];
    }
  }
}

