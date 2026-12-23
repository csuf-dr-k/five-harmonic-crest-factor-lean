module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1LRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.witness (-17 / 24) true))
            (Tree.witness (187 / 192) false)))
        (Tree.witness (85 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-47 / 64) true))
            (Tree.witness (63 / 64) false))
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (89 / 96) false)
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (61 / 64) false)))
                (Tree.witness (29 / 32) false))
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-73 / 96) true)))))
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.split
            (Tree.witness (-145 / 192) true)
            (Tree.witness (59 / 64) false)))))
    (Tree.split
      (Tree.witness (77 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (163 / 192) false)
                      (Tree.witness (-35 / 48) true))
                    (Tree.witness (25 / 32) false)))
                (Tree.witness (149 / 192) false)))
            (Tree.witness (35 / 48) false)))
        (Tree.witness (49 / 64) false))))

private theorem cover1LRL : Exterior true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 cover1LRLTree (by decide +kernel)

private def cover1LRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-51 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.witness (64 / 55) false))
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.witness (-157 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.witness (-155 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.split
                      (Tree.witness (-8) true)
                      (Tree.witness (-11 / 12) true)))
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 55) false)
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (-64 / 35) false)))
              (Tree.witness (-91 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.witness (47 / 48) false))
        (Tree.witness (-29 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-51 / 64) true)
        (Tree.witness (-55 / 64) true))
      (Tree.witness (-169 / 192) true)))

private theorem cover1LRRL : Exterior true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover1LRRLTree (by decide +kernel)

private def cover1LRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-48 / 7) true)
              (Tree.witness (163 / 192) false)))
          (Tree.witness (-96 / 5) true))
        (Tree.witness (-64 / 5) true))
      (Tree.split
        (Tree.witness (37 / 48) false)
        (Tree.split
          (Tree.witness (7 / 8) false)
          (Tree.witness (-25000000 / 319601) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 55) false)
                  (Tree.witness (151 / 192) false))
                (Tree.witness (-192 / 103) false))
              (Tree.split
                (Tree.witness (149 / 192) false)
                (Tree.witness (-192 / 97) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.witness (73 / 96) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-133 / 192) true)
                        (Tree.witness (-192 / 103) false))
                      (Tree.witness (-49 / 64) true))))
                (Tree.witness (-24 / 13) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (3 / 4) false))
                (Tree.witness (-173 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.witness (2 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (67 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.split
                          (Tree.witness (-96 / 47) false)
                          (Tree.split
                            (Tree.witness (43 / 64) false)
                            (Tree.witness (-127 / 192) true))))
                      (Tree.witness (45 / 64) false)))
                  (Tree.witness (127 / 192) false))
                (Tree.split
                  (Tree.witness (-96 / 47) false)
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.split
                (Tree.witness (127 / 192) false)
                (Tree.split
                  (Tree.witness (-64 / 31) false)
                  (Tree.witness (21 / 32) false))))))
        (Tree.split
          (Tree.witness (-2) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (-192 / 89) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (149 / 192) false)))
          (Tree.witness (41 / 64) false))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (71 / 96) false)
            (Tree.witness (-258869541 / 100000000) false))))))

private theorem cover1LRRR : Exterior true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover1LRRRTree (by decide +kernel)


private theorem cover1LRR : Exterior true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRRL) (hr.symm ▸ cover1LRRR)


private theorem cover1LR : Exterior true false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRL) (hr.symm ▸ cover1LRR)

public theorem cover1LR_checked : Exterior true false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1LR
private def cover1RLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) false)
            (Tree.split
              (Tree.witness (32 / 7) false)
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (32 / 7) false)))
            (Tree.witness (-55 / 64) true))
          (Tree.split
            (Tree.witness (96 / 19) false)
            (Tree.witness (-169 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (32 / 9) false)))
              (Tree.witness (192 / 55) false)))
          (Tree.witness (192 / 49) false)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (2169851 / 800000) false))))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover1RLRRR : Exterior true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover1RLRRRTree (by decide +kernel)

public theorem cover1RLRRR_checked : Exterior true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover1RLRRR
private def cover1RRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (95 / 96) false))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (63 / 64) false))
            (Tree.witness (-35 / 48) true)))
        (Tree.witness (-157 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.witness (47 / 48) false))
        (Tree.witness (-169 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 32) true)
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (1 / 192) false))
                (Tree.witness (-175 / 192) true))
              (Tree.witness (-61 / 64) true))))
        (Tree.witness (-57 / 64) true))
      (Tree.witness (-29 / 32) true)))

private theorem cover1RRLL : Exterior true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover1RRLLTree (by decide +kernel)

private def cover1RRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-101 / 192) true))
              (Tree.witness (41 / 48) false))
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.witness (175 / 192) false)))
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (-3 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (5 / 6) false)
                (Tree.witness (-73 / 96) true)))
            (Tree.witness (-11 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (71 / 96) false))
            (Tree.witness (-125 / 192) true))))
      (Tree.split
        (Tree.witness (41 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 64) false)
                (Tree.witness (-1) true))
              (Tree.witness (13 / 16) false)))
          (Tree.witness (71 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.split
                (Tree.witness (0) false)
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (-3 / 64) false))))
            (Tree.witness (0) false))
          (Tree.witness (-7 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-53 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (-57 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-5 / 96) false))
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 64) false)
                (Tree.witness (-77 / 96) true)))
            (Tree.witness (-13 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (173 / 192) false)
          (Tree.witness (-5 / 192) false))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (47 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) false)
                (Tree.witness (-89 / 96) true))
              (Tree.witness (73 / 96) false)))))))

private theorem cover1RRLR : Exterior true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover1RRLRTree (by decide +kernel)


private theorem cover1RRL : Exterior true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RRLL) (hr.symm ▸ cover1RRLR)

private def cover1RRRTree : Tree :=
  (Tree.split
    (Tree.witness (-173 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 89) false)
                      (Tree.witness (-7 / 8) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-25000000 / 319601) true)
                              (Tree.witness (-145 / 192) true))
                            (Tree.witness (-2 / 3) true))
                          (Tree.witness (-25000000 / 319601) true))
                        (Tree.split
                          (Tree.witness (-73 / 96) true)
                          (Tree.witness (-258869541 / 100000000) false)))
                      (Tree.witness (-35 / 48) true))))
                (Tree.witness (-73 / 96) true))
              (Tree.witness (-25 / 32) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.witness (-23 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2 / 3) false)
                  (Tree.witness (-185 / 192) true))
                (Tree.witness (125 / 192) false))
              (Tree.witness (-31 / 32) true)))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))))

private theorem cover1RRR : Exterior true false (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 cover1RRRTree (by decide +kernel)


private theorem cover1RR : Exterior true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover1RRL) (hr.symm ▸ cover1RRR)

public theorem cover1RR_checked : Exterior true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1RR
private def cover2LLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192) true)
          (Tree.witness (12 / 5) false))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 43) false)
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.witness (-31901933 / 100000000) true))))
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (192 / 91) false)))))))
      (Tree.split
        (Tree.witness (64) true)
        (Tree.split
          (Tree.witness (48) true)
          (Tree.witness (32 / 15) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 48) false)
              (Tree.witness (192 / 83) false))
            (Tree.witness (19 / 48) false)))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (23 / 64) false))
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (192 / 89) false))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-83 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 5) true)
          (Tree.witness (96 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (48) true))
            (Tree.witness (-25 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-29 / 64) true))
              (Tree.witness (96 / 7) true))
            (Tree.witness (-29 / 64) true))))))

private theorem cover2LLLL : Exterior false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover2LLLLTree (by decide +kernel)

private def cover2LLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (79 / 192) false)
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.witness (53 / 192) false))))
      (Tree.witness (64 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 3) false)
              (Tree.witness (192 / 109) false))
            (Tree.witness (29 / 96) false))
          (Tree.witness (47 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 49) false)
            (Tree.witness (19 / 48) false))
          (Tree.witness (11 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (13 / 48) false)))
              (Tree.witness (24 / 13) false)))
          (Tree.split
            (Tree.witness (12 / 7) false)
            (Tree.witness (55 / 192) false))))))

private theorem cover2LLLR : Exterior false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover2LLLRTree (by decide +kernel)


private theorem cover2LLL : Exterior false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLLL) (hr.symm ▸ cover2LLLR)

private def cover2LLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (-29 / 64) true)))
        (Tree.witness (-89 / 192) true)))
    (Tree.witness (-83 / 192) true))

private theorem cover2LLRL : Exterior false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover2LLRLTree (by decide +kernel)

private def cover2LLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-64 / 27) true)))
            (Tree.witness (96 / 55) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 101) false)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (192 / 103) false))
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (48 / 29) false))
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 29) false)
                      (Tree.witness (-258869541 / 100000000) true))
                    (Tree.witness (8 / 5) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.split
                          (Tree.witness (192 / 119) false)
                          (Tree.witness (-31901933 / 100000000) true)))
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (-31901933 / 100000000) true)))))
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 113) false)
                  (Tree.witness (-5 / 12) true))))))
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 3) false)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) true)
                        (Tree.witness (-8 / 3) true)))
                    (Tree.witness (32 / 21) false)))
                (Tree.witness (192 / 133) false)))
            (Tree.witness (192 / 125) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 89) false)
          (Tree.witness (-5 / 12) true))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.witness (-192 / 71) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.witness (-79 / 192) true))
                (Tree.witness (96 / 67) false))
              (Tree.witness (-64 / 23) true))))))
    (Tree.split
      (Tree.witness (96 / 59) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.witness (-49 / 96) true))
          (Tree.witness (-17 / 32) true))
        (Tree.witness (96 / 67) false))))

private theorem cover2LLRRL : Exterior false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover2LLRRLTree (by decide +kernel)

private def cover2LLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (21 / 64) false))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.split
                  (Tree.witness (19 / 64) false)
                  (Tree.witness (192 / 115) false))))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (1 / 4) false))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-19 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.witness (13 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.witness (-31901933 / 100000000) true)))))
        (Tree.witness (13 / 48) false)))
    (Tree.split
      (Tree.witness (-97 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (-258869541 / 100000000) true))
                  (Tree.witness (-67 / 192) true))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (-15 / 32) true))))
          (Tree.witness (-3 / 8) true))
        (Tree.witness (-83 / 192) true))))

private theorem cover2LLRRRL : Exterior false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 cover2LLRRRLTree (by decide +kernel)

private def cover2LLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (96 / 55) false))
            (Tree.witness (-25 / 48) true))
          (Tree.split
            (Tree.witness (64 / 35) false)
            (Tree.witness (-9 / 16) true)))
        (Tree.witness (-97 / 192) true))
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 192) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-1 / 2) true))))
          (Tree.witness (3 / 2) false))))
    (Tree.split
      (Tree.witness (-55 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (-35 / 64) true))
        (Tree.witness (-7 / 12) true))))

private theorem cover2LLRRRR : Exterior false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 cover2LLRRRRTree (by decide +kernel)


private theorem cover2LLRRR : Exterior false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LLRRRL) (hr.symm ▸ cover2LLRRRR)


private theorem cover2LLRR : Exterior false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LLRRL) (hr.symm ▸ cover2LLRRR)


private theorem cover2LLR : Exterior false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLRL) (hr.symm ▸ cover2LLRR)


private theorem cover2LL : Exterior false true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover2LLL) (hr.symm ▸ cover2LLR)

private def cover2LRLLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.split
              (Tree.witness (16) true)
              (Tree.witness (-24 / 7) false)))
          (Tree.witness (12) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.witness (-8 / 3) false))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.witness (-64 / 21) false))
          (Tree.witness (48 / 5) true)))))

private theorem cover2LRLL : Exterior false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover2LRLLTree (by decide +kernel)

private def cover2LRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 53) false)
            (Tree.witness (32 / 5) true))
          (Tree.witness (3 / 2) false))
        (Tree.witness (32 / 19) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (64 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (24 / 13) false))
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (192 / 17) true)
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.witness (-145 / 192) true))))))
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.witness (-47 / 64) true)))
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.witness (192 / 119) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 96) false)
                (Tree.witness (192 / 29) true))
              (Tree.witness (7 / 16) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.witness (-163 / 192) true))
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (48 / 31) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-51 / 64) true)
                        (Tree.witness (192 / 121) false))
                      (Tree.witness (1 / 48) true))
                    (Tree.witness (37 / 96) false))
                  (Tree.witness (-169 / 192) true))
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.split
                        (Tree.witness (-43 / 48) true)
                        (Tree.witness (24 / 5) true)))))))
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (71 / 192) false))))
        (Tree.split
          (Tree.witness (48 / 7) true)
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.witness (48 / 11) true)))))))

private theorem cover2LRLR : Exterior false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover2LRLRTree (by decide +kernel)


private theorem cover2LRL : Exterior false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LRLL) (hr.symm ▸ cover2LRLR)

private def cover2LRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (48 / 35) false))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-71 / 192) true))))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.witness (48 / 5) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.witness (27 / 32) false))
          (Tree.witness (-79 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.witness (96 / 79) false))
          (Tree.witness (-15 / 32) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 32) false)
                (Tree.witness (48 / 5) true))
              (Tree.witness (145 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (5 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (145 / 192) false)
                (Tree.witness (32 / 3) true))
              (Tree.witness (35 / 48) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.witness (95 / 96) false)))
          (Tree.witness (64 / 9) true)))
      (Tree.witness (63 / 64) false)))

private theorem cover2LRRLL : Exterior false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2LRRLLTree (by decide +kernel)

private def cover2LRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.witness (-37 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.witness (64 / 7) true))
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-1 / 2) true)))))
      (Tree.witness (-29 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16) true)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.split
                      (Tree.witness (-96 / 29) false)
                      (Tree.witness (-31901933 / 100000000) true))))
                (Tree.witness (32 / 3) true))
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (145 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 59) false)
                      (Tree.witness (71 / 96) false))
                    (Tree.witness (47 / 64) false)))
                (Tree.witness (96 / 13) true))
              (Tree.witness (3 / 4) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-3) false)
                      (Tree.witness (-31901933 / 100000000) true)))
                  (Tree.witness (-192 / 61) false))
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-96 / 29) false)))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.witness (-24 / 7) false)
              (Tree.witness (-3 / 8) true))))
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.witness (-48 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.split
                      (Tree.witness (-4) false)
                      (Tree.witness (-43 / 96) true)))
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (6) true))))))
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (96 / 17) true))
              (Tree.witness (-15 / 32) true)))
          (Tree.witness (-23 / 48) true)))))

private theorem cover2LRRLR : Exterior false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2LRRLRTree (by decide +kernel)


private theorem cover2LRRL : Exterior false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRRLL) (hr.symm ▸ cover2LRRLR)

private def cover2LRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.witness (32 / 25) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (192 / 35) true)))
          (Tree.witness (192 / 125) false))
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.witness (-131 / 192) true))))
      (Tree.split
        (Tree.witness (24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (64 / 15) true)))
          (Tree.witness (4) true)))))

private theorem cover2LRRR : Exterior false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover2LRRRTree (by decide +kernel)


private theorem cover2LRR : Exterior false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LRRL) (hr.symm ▸ cover2LRRR)


private theorem cover2LR : Exterior false true (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover2LRL) (hr.symm ▸ cover2LRR)


private theorem cover2L : Exterior false true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover2LL) (hr.symm ▸ cover2LR)

public theorem cover2L_checked : Exterior false true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover2L
private def cover3RLLLTree : Tree :=
  (Tree.split
    (Tree.witness (15 / 64) false)
    (Tree.split
      (Tree.witness (19 / 96) false)
      (Tree.split
        (Tree.witness (-57 / 64) true)
        (Tree.witness (3 / 16) false))))

private theorem cover3RLLL : Exterior false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover3RLLLTree (by decide +kernel)

public theorem cover3RLLL_checked : Exterior false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover3RLLL
private def cover3RLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (1 / 6) false)))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (1 / 6) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.split
                          (Tree.witness (-7 / 24) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (5 / 32) false)
                              (Tree.witness (192 / 59) false))
                            (Tree.witness (-19 / 64) true))))
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (-5 / 16) true))))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 53) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (192 / 53) false)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (48 / 13) false))
              (Tree.witness (96 / 29) false))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-31901933 / 100000000) true))))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 55) false)
                    (Tree.witness (37 / 192) false))
                  (Tree.split
                    (Tree.witness (16 / 5) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (96 / 31) false))))
                (Tree.witness (24 / 7) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (192 / 67) false)))))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.witness (-31901933 / 100000000) true)))

private theorem cover3RLLRLL : Exterior false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 cover3RLLRLLTree (by decide +kernel)

public theorem cover3RLLRLL_checked : Exterior false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := cover3RLLRLL
private def cover3RLLRLRLRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.witness (11 / 64) false))
        (Tree.witness (-24) true)))
    (Tree.witness (-32 / 13) false))

private theorem cover3RLLRLRLRLLLLRRLLL : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-96 / 5) true)
            (Tree.witness (1 / 6) false)))
        (Tree.witness (5 / 32) false))
      (Tree.split
        (Tree.witness (-64 / 3) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-96 / 5) true)
            (Tree.witness (5 / 32) false)))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRLLRLLL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 cover3RLLRLRLRLLLLRRLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (3) false)))
            (Tree.witness (-64 / 3) true)))
        (Tree.witness (-24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (31 / 192) false))))
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.witness (32 / 11) false)
            (Tree.witness (-24) true)))))
    (Tree.witness (-64 / 3) true))

private theorem cover3RLLRLRLRLLLLRRLLRLLRL : Exterior false false (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 21) false)
          (Tree.split
            (Tree.witness (3) false)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (3) false))))
        (Tree.witness (64 / 21) false))
      (Tree.witness (96 / 31) false))
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.witness (3) false)))

private theorem cover3RLLRLRLRLLLLRRLLRLLRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLLRLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.witness (3) false))))
          (Tree.witness (-64 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 21) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (64 / 21) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (3) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (3) false)
                  (Tree.witness (-24) true))
                (Tree.witness (-192 / 191) true))))))
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.witness (3) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (1 / 6) false)))
            (Tree.witness (5 / 32) false))
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.witness (1 / 6) false)))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 7) true)
                    (Tree.witness (5 / 32) false)))
                (Tree.witness (5 / 32) false)))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (192 / 65) false))
              (Tree.witness (192 / 65) false)))
          (Tree.witness (-192 / 7) true))
        (Tree.split
          (Tree.witness (3) false)
          (Tree.split
            (Tree.witness (192 / 65) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.split
                    (Tree.witness (32 / 11) false)
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (192 / 65) false))
              (Tree.witness (3) false)))))))

private theorem cover3RLLRLRLRLLLLRRLLRLLRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLLRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLLRLLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRLLRRR)


private theorem cover3RLLRLRLRLLLLRRLLRLLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRLLRR)


private theorem cover3RLLRLRLRLLLLRRLLRLL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRLLR)

private def cover3RLLRLRLRLLLLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (192 / 65) false))
                  (Tree.witness (31 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-192 / 7) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-24) true)
                      (Tree.witness (31 / 192) false)))))))
          (Tree.witness (11 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (-192 / 7) true))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-192 / 7) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (3) false))
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (5 / 32) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (192 / 65) false)))
                  (Tree.witness (1 / 6) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24) true)
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (-32) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-32) true))))))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (32 / 11) false))
                  (Tree.witness (5 / 32) false)))))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRLLRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLLRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRLR)

private def cover3RLLRLRLRLLLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 27) false)
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (-1) true))
            (Tree.witness (-192 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (192 / 65) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (-1) true))
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (192 / 65) false))))
                (Tree.witness (-192 / 7) true)))))
        (Tree.witness (-12 / 5) false))))

private theorem cover3RLLRLRLRLLLLRRLLRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 79) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.witness (-192 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1) true))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-192 / 191) true))
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.split
                      (Tree.witness (-32) true)
                      (Tree.split
                        (Tree.witness (192 / 65) false)
                        (Tree.split
                          (Tree.witness (32 / 11) false)
                          (Tree.split
                            (Tree.witness (-1) true)
                            (Tree.witness (32 / 11) false))))))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (-192 / 7) true)
                              (Tree.witness (5 / 32) false)))
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-32) true))
                      (Tree.witness (31 / 192) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-24) true)
                      (Tree.witness (-1) true)))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (-1) true)))))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-32) true))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-32) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-192 / 191) true))
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))))))
        (Tree.witness (-192 / 79) false))))

private theorem cover3RLLRLRLRLLLLRRLLRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLLRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRRR)


private theorem cover3RLLRLRLRLLLLRRLLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLRR)


private theorem cover3RLLRLRLRLLLLRRLL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLLR)

private def cover3RLLRLRLRLLLLRRLRLTree : Tree :=
  (Tree.witness (-24) true)

private theorem cover3RLLRLRLRLLLLRRLRL : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (3) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-24) true))
      (Tree.witness (192 / 65) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRLRRLL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.split
            (Tree.witness (192 / 65) false)
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (192 / 65) false))
                (Tree.witness (-32) true)))))
        (Tree.witness (32 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 11) false)
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 7) true)
                  (Tree.witness (1 / 6) false))
                (Tree.witness (32 / 11) false))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-29 / 96) true)))))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.witness (32 / 11) false))))
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-32) true)))
            (Tree.witness (-192 / 7) true)))
        (Tree.witness (-32) true))))

private theorem cover3RLLRLRLRLLLLRRLRRLRLL : Exterior false false (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (3) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 65) false)
          (Tree.split
            (Tree.witness (192 / 65) false)
            (Tree.witness (31 / 192) false)))
        (Tree.witness (3) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRLRRLRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLRRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.witness (-192 / 7) true)))
              (Tree.witness (-32) true))))
        (Tree.witness (192 / 65) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (5 / 32) false)))
                (Tree.witness (31 / 192) false))
              (Tree.witness (32 / 11) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.split
                    (Tree.witness (192 / 67) false)
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (1 / 6) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 67) false)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (31 / 192) false))))
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (192 / 67) false)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-192 / 5) true))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (192 / 67) false))))))))
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (192 / 65) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (192 / 67) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.witness (32 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (32 / 11) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRLLLLRRLRRLRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRLRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-3 / 8), (-11 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-11 / 32), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRLRRLRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRLRLR)

private def cover3RLLRLRLRLLLLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (-32) true))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRLRRLRR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRLRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRLRR)


private theorem cover3RLLRLRLRLLLLRRLRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRLR)

private def cover3RLLRLRLRLLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.witness (-192 / 7) true)))
            (Tree.witness (-32) true)))
        (Tree.witness (-24) true)))
    (Tree.witness (-32) true))

private theorem cover3RLLRLRLRLLLLRRLRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRRRLLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRLRRRRLL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 67) false)
                (Tree.witness (-32) true))
              (Tree.witness (32 / 11) false))
            (Tree.witness (32 / 11) false)))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (-192 / 191) true))
                    (Tree.witness (-32) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32) true)
                      (Tree.witness (-192 / 191) true))
                    (Tree.witness (192 / 67) false)))
                (Tree.witness (-64 / 63) true)))
            (Tree.witness (-192 / 5) true)))))
    (Tree.split
      (Tree.witness (-192 / 7) true)
      (Tree.witness (192 / 67) false)))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-29 / 32), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-29 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRLRRRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.witness (31 / 192) false))
        (Tree.witness (-32) true)))
    (Tree.witness (-192 / 7) true))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRLL : Exterior false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRLRRRRLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (32 / 11) false))
            (Tree.witness (5 / 32) false))
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (5 / 32) false)))))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (32 / 11) false))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.witness (-32) true))
        (Tree.witness (32 / 11) false)))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 67) false)
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (31 / 192) false))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (48 / 17) false)))))
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.witness (192 / 67) false)
            (Tree.witness (5 / 32) false))))))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLRRRRLRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRLRRRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (192 / 67) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-32) true))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-48 / 47) true)))
      (Tree.split
        (Tree.witness (-32) true)
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.witness (-192 / 5) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-32) true))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.witness (-192 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (5 / 32) false))
              (Tree.witness (192 / 67) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (192 / 67) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-192 / 5) true))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-64 / 63) true)))
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (48 / 17) false)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 67) false)
                    (Tree.witness (5 / 32) false))
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-192 / 5) true)))))))))))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLRRRRLRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRLRR)


private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRLR)

private def cover3RLLRLRLRLLLLRRLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-32) true)
    (Tree.split
      (Tree.witness (192 / 67) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.witness (192 / 67) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (192 / 67) false)
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (192 / 67) false))
                  (Tree.witness (-192 / 5) true)))))
          (Tree.witness (48 / 17) false)))))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (21 / 32), (11 / 16)⟩ : Box) 0 cover3RLLRLRLRLLLLRRLRRRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRRRLRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRLRRRRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-29 / 32), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-29 / 32), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRLR)

private def cover3RLLRLRLRLLLLRRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 7) true)
    (Tree.split
      (Tree.witness (-192 / 77) false)
      (Tree.witness (-32) true)))

private theorem cover3RLLRLRLRLLLLRRLRRRRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLLRRLRRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRLRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRLR)

private def cover3RLLRLRLRLLLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (-25000000 / 319601) true)))

private theorem cover3RLLRLRLRLLLLRRLRRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRLRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRLRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRLRR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRRR)


private theorem cover3RLLRLRLRLLLLRRLR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLRR)


private theorem cover3RLLRLRLRLLLLRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRLR)

public theorem cover3RLLRLRLRLLLLRRL_checked : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRL
private def cover3RLLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (-31901933 / 100000000) true)
                              (Tree.witness (7642543 / 50000000) false)))
                          (Tree.witness (7642543 / 50000000) false)))))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLR : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3RLLRLRLRLLRTree (by decide +kernel)

public theorem cover3RLLRLRLRLLR_checked : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRLLR
private def cover3RLLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-258869541 / 100000000) false)
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-192 / 73) false)
                    (Tree.witness (-25000000 / 319601) true)))
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-25000000 / 319601) true))))

private theorem cover3RLLRLRLRLRL : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 cover3RLLRLRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.witness (-59 / 192) true))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.witness (-258869541 / 100000000) false))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRLRRL : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-258869541 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-25000000 / 319601) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-258869541 / 100000000) false)
                                  (Tree.witness (-21 / 64) true))
                                (Tree.witness (-31901933 / 100000000) true))
                              (Tree.witness (-258869541 / 100000000) false))))
                        (Tree.split
                          (Tree.witness (-192 / 73) false)
                          (Tree.witness (-31901933 / 100000000) true)))
                      (Tree.witness (-258869541 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-25000000 / 319601) true)
                            (Tree.split
                              (Tree.witness (-31901933 / 100000000) true)
                              (Tree.witness (-25000000 / 319601) true)))
                          (Tree.witness (-192) true))
                        (Tree.witness (-31901933 / 100000000) true))
                      (Tree.witness (-258869541 / 100000000) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-258869541 / 100000000) false)))
                  (Tree.witness (-31901933 / 100000000) true)))
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-192 / 73) false)))
                  (Tree.witness (192) true))
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-192 / 73) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-192 / 73) false)))
          (Tree.witness (-65 / 192) true)))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRLRRR : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 cover3RLLRLRLRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLRR : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLRRR)


private theorem cover3RLLRLRLRLR : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRLRR)

public theorem cover3RLLRLRLRLR_checked : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRLR
private def cover3RLLRLRLRRLLLLRRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLLLLRRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRL_checked : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := cover3RLLRLRLRRLLLLRRL
private def cover3RLLRLRLRRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.split
            (Tree.witness (64 / 23) false)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLLTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRRLL_checked : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLL
private def cover3RLLRLRLRRLLLLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.split
                    (Tree.witness (192 / 67) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (192 / 67) false))))
                (Tree.witness (192 / 67) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (48 / 17) false))))
        (Tree.witness (192 / 67) false)))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLLLRLLTree : Tree :=
  (Tree.witness (-64 / 63) true)

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRLLLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (48 / 17) false)))
                (Tree.witness (-64 / 63) true))
              (Tree.witness (-64 / 63) true))
            (Tree.witness (48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-48 / 47) true))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 77) false)
                    (Tree.witness (48 / 17) false))
                  (Tree.split
                    (Tree.witness (-192 / 77) false)
                    (Tree.witness (64 / 23) false))))
              (Tree.witness (48 / 17) false))))
        (Tree.witness (-32 / 31) true))
      (Tree.witness (-192 / 187) true))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 17) false)
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.witness (-48 / 19) false)
            (Tree.witness (48 / 17) false))))
      (Tree.witness (192 / 67) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRLLLRLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.witness (64 / 23) false)))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-192 / 185) true))
      (Tree.witness (-192 / 187) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 17) false)
                        (Tree.witness (-192 / 77) false))
                      (Tree.witness (48 / 17) false))
                    (Tree.witness (48 / 17) false))))
              (Tree.witness (48 / 17) false))
            (Tree.witness (192 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (64 / 23) false))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (5 / 32) false))
            (Tree.witness (64 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 19) false)
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.witness (48 / 17) false)))
          (Tree.split
            (Tree.witness (-48 / 19) false)
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-192 / 77) false))))))
      (Tree.split
        (Tree.witness (48 / 17) false)
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.split
            (Tree.witness (-48 / 47) true)
            (Tree.witness (48 / 17) false))))))

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRLLLRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRLLR)

private def cover3RLLRLRLRRLLLLRRRLRLLLRLRLRTree : Tree :=
  (Tree.witness (-192 / 77) false)

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRLLLRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRLR)

private def cover3RLLRLRLRRLLLLRRRLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 17) false)
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (192 / 67) false)))
    (Tree.witness (-1) true))

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLRR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRLLLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLLLRLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRLLLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRLR)

private def cover3RLLRLRLRRLLLLRRRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 23) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (48 / 17) false))
                          (Tree.witness (7642543 / 50000000) false)))
                      (Tree.witness (64 / 23) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (48 / 17) false))
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (7642543 / 50000000) false)))))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 17) false)
                        (Tree.witness (-32 / 31) true))
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-96 / 95) true))))

private theorem cover3RLLRLRLRRLLLLRRRLRLLLRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLLR)

private def cover3RLLRLRLRRLLLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.witness (-96 / 95) true))

private theorem cover3RLLRLRLRRLLLLRRRLRLLR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLLR)

private def cover3RLLRLRLRRLLLLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 19) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (48 / 17) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (64 / 23) false))))
              (Tree.witness (48 / 17) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.witness (64 / 23) false))
                    (Tree.witness (48 / 17) false)))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (64 / 23) false))
            (Tree.witness (64 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48 / 19) false)))
                    (Tree.witness (64 / 23) false))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 23) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-48 / 19) false))
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-48 / 19) false)))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-48 / 19) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (-48 / 19) false))
              (Tree.witness (64 / 23) false)))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRLRLRRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (-48 / 19) false))
                    (Tree.witness (64 / 23) false))
                  (Tree.witness (64 / 23) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.split
                        (Tree.witness (64 / 23) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (64 / 23) false))))
                    (Tree.witness (64 / 23) false))))
              (Tree.witness (-48 / 19) false))
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 19) false)
                    (Tree.witness (64 / 23) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (96 / 35) false))))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-64 / 25) false))
            (Tree.witness (7642543 / 50000000) false)))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (64 / 23) false))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (-64 / 25) false)
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 23) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 19) false)
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (-258869541 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (-64 / 25) false)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-258869541 / 100000000) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 25) false)
                        (Tree.split
                          (Tree.witness (-64 / 25) false)
                          (Tree.witness (96 / 35) false)))
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (-258869541 / 100000000) false))))))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (96 / 35) false))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLLR)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (2169851 / 800000) false))))
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.witness (-64 / 25) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (-258869541 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) false)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-258869541 / 100000000) false))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.witness (-64 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.witness (96 / 35) false))
              (Tree.witness (2169851 / 800000) false)))
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRLRLRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLLR)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (2169851 / 800000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 31) true)
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (-192 / 185) true)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRLR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRLRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRLR)

private def cover3RLLRLRLRRLLLLRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRLRLRRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRLRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRLRLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRLR)

private def cover3RLLRLRLRRLLLLRRRLRLRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRLRR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRLR)

public theorem cover3RLLRLRLRRLLLLRRRLRL_checked : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRL

end CFM.Five.PhaseCover
