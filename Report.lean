import RealKFull
open RealKFull

-- Output for cross-checks only. None of the proofs uses these commands.
#eval [bits,shift,arch12,arch6,massLimit,feeSaving,yCost]
#eval ([(2,1,0),(3,1,1),(5,1,2),(11,1,3),(17,1,4),(19,1,4),(37,1,5),(41,1,5),(73,1,6),
        (27,2,3),(4357,1000,2),(17256,10000,0),(1852,1000,0),(100,1,6),
        (62831852,10^7,2),(1000000,381966,1),(4,3,0),(9,8,0),(3,2,0)] :
      List (Nat × Nat × Nat)).map (fun (a,b,e) => [a,b,lo a b e,up a b e])
#eval (List.range 32).map (fun i => [rootUp (33+i) (33+i),rootUp (33+i) (32-i)])
#eval entries.map (fun x => [x.D,x.limit,x.last,x.reciprocal] ++
    [5,6,7,8].flatMap (fun k => [x.heightUp k,x.binaryUp k,num x k,den k]))
#eval entries.map (fun x => [x.D,sqrtLo x.D,unitFloor x.D,unitUp x.D])
