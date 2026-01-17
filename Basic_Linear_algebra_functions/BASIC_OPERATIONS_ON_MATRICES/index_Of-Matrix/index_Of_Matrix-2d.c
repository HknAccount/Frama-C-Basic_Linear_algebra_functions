/*
frama-c -wp index_of_Matrix-2d.c
[kernel] Parsing index_of_Matrix-2d.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 22 goals scheduled
[wp] Proved goals:   24 / 24
  Terminating:       1
  Unreachable:       1
  Qed:              14 (5ms-5ms-25ms)
  Alt-Ergo 2.5.4:    8 (7ms-27ms-80ms)
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <assert.h>

#define rows        5
#define columns        10

/*@
  requires \valid( arr[0 .. (rows-1)] + (0 .. (columns-1)) );
  requires \valid( arr_two[0 .. (rows-1)] + (0 .. (columns-1)) );
  requires \separated(
    arr[0 .. (rows-1)] + (0 .. (columns-1)),
    arr_two[0 .. (rows-1)] + (0 .. (columns-1))
  );



  assigns arr_two[0 .. (rows-1)][0 .. (columns-1)];

  ensures \forall integer a,b;
    0 <= a < rows && 0 <= b < columns ==>
      arr_two[a][b] == arr[a][b] + 1;
*/

void init_2D_2(int arr[rows][columns],int arr_two[rows][columns]){
    /*@
        loop invariant 0 <= i <= rows;
        loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_two[a][b] == arr[a][b]+1 ;
        loop assigns i, arr_two[0 .. (rows-1)][0..(columns-1)];
        loop variant rows - i;
    */
    for(int i=0; i<rows; i++) {
        /*@
            loop invariant 0 <= j <= columns;
            loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_two[a][b] == arr[a][b] +1;
            loop invariant \forall integer b; 0<=b<j ==> arr_two[i][b] == arr[i][b]+1;
            loop assigns j, arr_two[i][0..(columns-1)];
            loop variant columns - j;
        */
        for(int j=0; j<columns; j++) {
            arr_two[i][j] = arr[i][j]+1;
        }
    }
}