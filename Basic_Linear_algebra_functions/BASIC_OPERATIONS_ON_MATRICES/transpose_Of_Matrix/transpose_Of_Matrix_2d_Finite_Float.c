#include <stdio.h>

#define rows        5
#define columns        10

/*@
   
    requires \valid( arr[0 .. (rows-1)]+(0..(columns-1)) );
	
    requires \valid( arr_transpose[0 .. (columns-1)]+(0..(rows-1)) );
	
	requires \separated( arr[0 .. (rows-1)]+(0..(columns-1)),arr_transpose[0 .. (columns-1)]+(0..(rows-1)));
	
    assigns arr_transpose[0 .. (columns-1)][0..(rows-1)];
    ensures \forall integer a,b; 0<=a<rows && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
*/
void transpose_of_a_matrix_2D_int(float arr[rows][columns],float arr_transpose[columns][rows]){
    /*@
        loop invariant 0 <= i <= rows;
        loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
        loop assigns i, arr_transpose[0 .. (columns-1)][0..(rows-1)];
        loop variant rows - i;
    */
    for(int i=0; i<rows; i++) {
        /*@
            loop invariant 0 <= j <= columns;
            loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
            loop invariant \forall integer b; 0<=b<j ==> arr_transpose[b][i] == arr[i][b];
            loop assigns j, arr_transpose[0..(columns-1)][i];
            loop variant columns - j;
        */
        for(int j=0; j<columns; j++) {
            arr_transpose[j][i] = arr[i][j];
        }
    }
}

/*
int main() {
    float arr[rows][columns] = {
        {1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0},
        {2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 3.0},
        {3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, 4.0},
        {4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9, 5.0},
        {5.1, 5.2, 5.3, 5.4, 5.5, 5.6, 5.7, 5.8, 5.9, 6.0}
    };

    float arr_transpose[columns][rows];

    transpose_of_a_matrix_2D_int(arr, arr_transpose);

    printf("Original array:\n");
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < columns; j++) {
            printf("%.1f ", arr[i][j]);
        }
        printf("\n");
    }

    printf("\nTransposed array:\n");
    for (int i = 0; i < columns; i++) {
        for (int j = 0; j < rows; j++) {
            printf("%.1f ", arr_transpose[i][j]);
        }
        printf("\n");
    }

    return 0;
}
*/