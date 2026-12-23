module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1RLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 19) true)
                        (Tree.split
                          (Tree.witness (53 / 192) false)
                          (Tree.split
                            (Tree.witness (-192 / 37) true)
                            (Tree.split
                              (Tree.witness (16 / 3) false)
                              (Tree.witness (-192 / 35) true)))))
                      (Tree.witness (-16 / 3) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 7) false)
                        (Tree.split
                          (Tree.witness (-79 / 96) true)
                          (Tree.witness (6) false)))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-51 / 64) true)
                          (Tree.witness (32 / 5) false))
                        (Tree.split
                          (Tree.witness (-163 / 192) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (96 / 17) false)
                              (Tree.witness (-96 / 17) true))
                            (Tree.witness (-13 / 16) true)))))))
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (11 / 48) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (53 / 192) false)
                              (Tree.witness (-64 / 11) true))
                            (Tree.witness (47 / 192) false)))
                        (Tree.witness (43 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 24) true)
                          (Tree.split
                            (Tree.witness (-192 / 35) true)
                            (Tree.witness (1 / 4) false)))
                        (Tree.witness (7 / 32) false)))
                    (Tree.witness (11 / 48) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 16) true)
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-16 / 3) true)
                        (Tree.witness (-79 / 96) true))
                      (Tree.witness (-157 / 192) true))))
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-163 / 192) true)
                          (Tree.witness (-64 / 11) true))
                        (Tree.witness (7 / 32) false))
                      (Tree.witness (-5 / 6) true))
                    (Tree.witness (-7 / 8) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (32 / 5) false))
                (Tree.witness (-43 / 48) true))
              (Tree.witness (-53 / 64) true))))
        (Tree.witness (11 / 48) false))
      (Tree.split
        (Tree.witness (-77 / 96) true)
        (Tree.witness (-41 / 48) true)))
    (Tree.witness (-163 / 192) true))

private theorem cover1RLRL : Exterior true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover1RLRLTree (by decide +kernel)

public theorem cover1RLRL_checked : Exterior true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover1RLRL
private def cover1RLRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 25) true)
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.witness (-64 / 7) true)))
        (Tree.witness (-64 / 33) false))
      (Tree.witness (-11 / 12) true))
    (Tree.split
      (Tree.witness (-192 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-89 / 96) true)
                    (Tree.witness (192 / 49) false))
                  (Tree.split
                    (Tree.witness (-61 / 64) true)
                    (Tree.witness (48 / 13) false)))
                (Tree.witness (-175 / 192) true)))
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.witness (32 / 9) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 19) true)
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-192 / 17) true)))
                (Tree.witness (-32 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 9) false)
                        (Tree.witness (-192 / 17) true))
                      (Tree.witness (-181 / 192) true)))
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-23 / 24) true)
                            (Tree.witness (192 / 53) false))
                          (Tree.witness (11 / 64) false))
                        (Tree.witness (-181 / 192) true))
                      (Tree.witness (-31 / 32) true))))
                (Tree.witness (-185 / 192) true)))
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (24 / 7) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 17) true)
                      (Tree.witness (32 / 9) false))
                    (Tree.witness (32 / 9) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-12) true)
                      (Tree.witness (-181 / 192) true))
                    (Tree.witness (64 / 19) false)))))))
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.witness (-181 / 192) true)
            (Tree.witness (-96 / 7) true))))))

private theorem cover1RLRRLRRLLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLRRLLLLTree (by decide +kernel)

private def cover1RLRRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 64) false)
      (Tree.witness (-64 / 31) false))
    (Tree.witness (-31 / 32) true))

private theorem cover1RLRRLRRLLLRL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover1RLRRLRRLLLRLTree (by decide +kernel)

private def cover1RLRRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-12) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.witness (17 / 96) false))
        (Tree.witness (-192 / 13) true)))
    (Tree.witness (-12) true))

private theorem cover1RLRRLRRLLLRRL : Exterior true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLRRLLLRRLTree (by decide +kernel)

private def cover1RLRRLRRLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (19 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 32) true)
          (Tree.witness (-192 / 17) true))
        (Tree.witness (11 / 64) false)))
    (Tree.witness (11 / 64) false))

private theorem cover1RLRRLRRLLLRRRLLL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover1RLRRLRRLLLRRRLLLTree (by decide +kernel)

private def cover1RLRRLRRLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.witness (-12) true)
                  (Tree.witness (19 / 96) false))))
            (Tree.witness (-64 / 5) true)))
        (Tree.witness (-192 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.witness (-96 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) false)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (192 / 59) false)))
            (Tree.witness (-16) true)))))
    (Tree.witness (-96 / 7) true))

private theorem cover1RLRRLRRLLLRRRLLRL : Exterior true false (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover1RLRRLRRLLLRRRLLRLTree (by decide +kernel)

private def cover1RLRRLRRLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 55) false)
              (Tree.witness (35 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (24 / 7) false))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (96 / 29) false))))
          (Tree.witness (24 / 7) false))
        (Tree.witness (24 / 7) false))
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 19) false)
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (64 / 19) false))))
          (Tree.witness (24 / 7) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.split
                  (Tree.witness (-64 / 5) true)
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-187 / 192) true)))))
            (Tree.witness (-64 / 5) true))
          (Tree.witness (-187 / 192) true))
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.witness (64 / 19) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (-31 / 32) true))
          (Tree.witness (-191 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.witness (96 / 29) false))
                (Tree.witness (96 / 29) false))
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (16 / 5) false)))
            (Tree.witness (-16) true))
          (Tree.split
            (Tree.witness (96 / 29) false)
            (Tree.split
              (Tree.witness (16 / 5) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 59) false))))))))

private theorem cover1RLRRLRRLLLRRRLLRR : Exterior true false (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover1RLRRLRRLLLRRRLLRRTree (by decide +kernel)


private theorem cover1RLRRLRRLLLRRRLLR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRLLLRRRLLRL) (hr.symm ▸ cover1RLRRLRRLLLRRRLLRR)


private theorem cover1RLRRLRRLLLRRRLL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRLLLRRRLLL) (hr.symm ▸ cover1RLRRLRRLLLRRRLLR)

private def cover1RLRRLRRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (37 / 192) false)
                        (Tree.witness (-192 / 13) true))
                      (Tree.witness (35 / 192) false)))
                  (Tree.witness (11 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.split
                      (Tree.witness (-192 / 13) true)
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (-16) true))))
                  (Tree.witness (17 / 96) false)))))
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.witness (-192 / 11) true))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (11 / 64) false)))))
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (-16) true))
                      (Tree.witness (17 / 96) false)))
                  (Tree.witness (1 / 6) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.witness (-192 / 13) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 11) true)
                          (Tree.witness (1 / 6) false))
                        (Tree.witness (-16) true))))
                  (Tree.witness (11 / 64) false)))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.split
                          (Tree.witness (16 / 5) false)
                          (Tree.witness (31 / 192) false)))
                      (Tree.witness (1 / 6) false)))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (5 / 32) false)))))

private theorem cover1RLRRLRRLLLRRRLR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 3 cover1RLRRLRRLLLRRRLRTree (by decide +kernel)


private theorem cover1RLRRLRRLLLRRRL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRLLLRRRLL) (hr.symm ▸ cover1RLRRLRRLLLRRRLR)

private def cover1RLRRLRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-187 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-191 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 5) true)
                (Tree.witness (-31 / 32) true)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-192 / 13) true)
                (Tree.witness (-95 / 96) true))))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-95 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-16) true)))
          (Tree.witness (-64 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16) true)
                    (Tree.split
                      (Tree.witness (-95 / 96) true)
                      (Tree.witness (-192 / 11) true)))
                  (Tree.witness (-95 / 96) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1) true))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-1) true)))))

private theorem cover1RLRRLRRLLLRRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 2 cover1RLRRLRRLLLRRRRTree (by decide +kernel)


private theorem cover1RLRRLRRLLLRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRLLLRRRL) (hr.symm ▸ cover1RLRRLRRLLLRRRR)


private theorem cover1RLRRLRRLLLRR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRLLLRRL) (hr.symm ▸ cover1RLRRLRRLLLRRR)


private theorem cover1RLRRLRRLLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRLLLRL) (hr.symm ▸ cover1RLRRLRRLLLRR)


private theorem cover1RLRRLRRLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRLLLL) (hr.symm ▸ cover1RLRRLRRLLLR)

private def cover1RLRRLRRLLRTree : Tree :=
  (Tree.witness (-24 / 11) false)

private theorem cover1RLRRLRRLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover1RLRRLRRLLRTree (by decide +kernel)


private theorem cover1RLRRLRRLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRLLL) (hr.symm ▸ cover1RLRRLRRLLR)

private def cover1RLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (96 / 25) false))
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (32 / 9) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 53) false)
                    (Tree.witness (-47 / 48) true))
                  (Tree.witness (-63 / 64) true)))
              (Tree.witness (-47 / 48) true)))
          (Tree.split
            (Tree.witness (192 / 49) false)
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 7) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (192 / 55) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (64 / 19) false))))
                  (Tree.witness (32 / 9) false)))
              (Tree.witness (5 / 32) false))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.witness (-1) true))

private theorem cover1RLRRLRRLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1RLRRLRRLRTree (by decide +kernel)


private theorem cover1RLRRLRRL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRLL) (hr.symm ▸ cover1RLRRLRRLR)

private def cover1RLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 55) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (192 / 55) false))
            (Tree.witness (64 / 19) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.witness (96 / 31) false))
          (Tree.witness (-64 / 3) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 5) false)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (96 / 31) false)))

private theorem cover1RLRRLRRRLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 3 cover1RLRRLRRRLLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLLTree : Tree :=
  (Tree.witness (-192 / 11) true)

private theorem cover1RLRRLRRRLLRLL : Exterior true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover1RLRRLRRRLLRLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.witness (192 / 59) false))
            (Tree.witness (192 / 59) false)))
        (Tree.witness (-192 / 13) true))
      (Tree.witness (192 / 61) false))
    (Tree.witness (16 / 5) false))

private theorem cover1RLRRLRRRLLRLRLL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 cover1RLRRLRRRLLRLRLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16) true)
          (Tree.split
            (Tree.witness (192 / 61) false)
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (192 / 61) false))
                (Tree.witness (192 / 61) false)))))
        (Tree.witness (96 / 31) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.witness (192 / 61) false)))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (3 / 16) false))))))
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.witness (96 / 31) false))))
    (Tree.split
      (Tree.witness (-192 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 5) true)
                      (Tree.witness (17 / 96) false))
                    (Tree.witness (-192 / 11) true)))))
            (Tree.witness (-192 / 11) true)))
        (Tree.witness (-64 / 3) true))))

private theorem cover1RLRRLRRRLLRLRLRLL : Exterior true false (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover1RLRRLRRRLLRLRLRLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 59) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 61) false)
            (Tree.split
              (Tree.witness (192 / 61) false)
              (Tree.witness (11 / 64) false)))
          (Tree.witness (11 / 64) false))
        (Tree.witness (192 / 59) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 5) false)
                    (Tree.witness (-192 / 11) true))
                  (Tree.witness (16 / 5) false))
                (Tree.witness (16 / 5) false)))
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.split
                    (Tree.witness (192 / 61) false)
                    (Tree.witness (-96 / 5) true)))
                (Tree.witness (64 / 21) false))))
          (Tree.witness (192 / 61) false))
        (Tree.witness (16 / 5) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (192 / 61) false))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.split
                      (Tree.witness (64 / 21) false)
                      (Tree.witness (1 / 6) false)))
                  (Tree.witness (1 / 6) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.witness (11 / 64) false))
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.witness (96 / 31) false)))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 5) true)
                      (Tree.witness (11 / 64) false))
                    (Tree.witness (-96 / 5) true))
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (96 / 31) false))
                      (Tree.witness (1 / 6) false)))))))
          (Tree.split
            (Tree.witness (96 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (16 / 5) false))
              (Tree.witness (1 / 6) false))))
        (Tree.witness (192 / 65) false))))

private theorem cover1RLRRLRRRLLRLRLRLR : Exterior true false (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover1RLRRLRRRLLRLRLRLRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLRLRLRL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRRLLRLRLRLL) (hr.symm ▸ cover1RLRRLRRRLLRLRLRLR)

private def cover1RLRRLRRRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 31) false)
      (Tree.witness (-24) true))
    (Tree.witness (2169851 / 800000) false))

private theorem cover1RLRRLRRRLLRLRLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 cover1RLRRLRRRLLRLRLRRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLRLRLR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRRLLRLRLRL) (hr.symm ▸ cover1RLRRLRRRLLRLRLRR)


private theorem cover1RLRRLRRRLLRLRL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRRLLRLRLL) (hr.symm ▸ cover1RLRRLRRRLLRLRLR)

private def cover1RLRRLRRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.split
                (Tree.witness (16 / 5) false)
                (Tree.witness (-192 / 11) true)))
            (Tree.witness (64 / 21) false)))
        (Tree.witness (-192 / 11) true)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-96 / 5) true))))

private theorem cover1RLRRLRRRLLRLRRL : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 cover1RLRRLRRRLLRLRRLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRRRLLTree : Tree :=
  (Tree.witness (-16) true)

private theorem cover1RLRRLRRRLLRLRRRLL : Exterior true false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover1RLRRLRRRLLRLRRRLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 61) false)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (192 / 61) false)))
                (Tree.witness (-96 / 5) true))
              (Tree.witness (96 / 31) false))
            (Tree.witness (192 / 61) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-96 / 5) true))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (-192 / 11) true)
      (Tree.witness (96 / 31) false)))

private theorem cover1RLRRLRRRLLRLRRRLRLL : Exterior true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 3 cover1RLRRLRRRLLRLRRRLRLLTree (by decide +kernel)

private def cover1RLRRLRRRLLRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 5) true)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.witness (17 / 96) false))
                (Tree.witness (-96 / 5) true)))))
        (Tree.witness (-192 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-192 / 11) true)
                      (Tree.witness (-1) true)))
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 31) false)
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 5) true)
                      (Tree.witness (96 / 31) false))
                    (Tree.witness (-64 / 3) true))))
              (Tree.witness (192 / 61) false)))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 21) false)
                  (Tree.witness (31 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (64 / 21) false))
                  (Tree.witness (1 / 6) false)))
              (Tree.witness (11 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 3) true)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-64 / 3) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (-64 / 3) true)
      (Tree.split
        (Tree.witness (64 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.witness (96 / 31) false))
            (Tree.witness (96 / 31) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (192 / 65) false))
            (Tree.witness (3) false))))))

private theorem cover1RLRRLRRRLLRLRRRLRLR : Exterior true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover1RLRRLRRRLLRLRRRLRLRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLRLRRRLRL : Exterior true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRRLLRLRRRLRLL) (hr.symm ▸ cover1RLRRLRRRLLRLRRRLRLR)

private def cover1RLRRLRRRLLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 5) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 41) false)
        (Tree.witness (-1) true))
      (Tree.witness (-24) true)))

private theorem cover1RLRRLRRRLLRLRRRLRR : Exterior true false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound true false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 cover1RLRRLRRRLLRLRRRLRRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLRLRRRLR : Exterior true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRRLLRLRRRLRL) (hr.symm ▸ cover1RLRRLRRRLLRLRRRLRR)


private theorem cover1RLRRLRRRLLRLRRRL : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRRLLRLRRRLL) (hr.symm ▸ cover1RLRRLRRRLLRLRRRLR)

private def cover1RLRRLRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.witness (32 / 11) false)
      (Tree.witness (-24) true)))

private theorem cover1RLRRLRRRLLRLRRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 cover1RLRRLRRRLLRLRRRRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLRLRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRRLLRLRRRL) (hr.symm ▸ cover1RLRRLRRRLLRLRRRR)


private theorem cover1RLRRLRRRLLRLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRRLLRLRRL) (hr.symm ▸ cover1RLRRLRRRLLRLRRR)


private theorem cover1RLRRLRRRLLRLR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRRLLRLRL) (hr.symm ▸ cover1RLRRLRRRLLRLRR)


private theorem cover1RLRRLRRRLLRL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRRLLRLL) (hr.symm ▸ cover1RLRRLRRRLLRLR)

private def cover1RLRRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover1RLRRLRRRLLRR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover1RLRRLRRRLLRRTree (by decide +kernel)


private theorem cover1RLRRLRRRLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRRLLRL) (hr.symm ▸ cover1RLRRLRRRLLRR)


private theorem cover1RLRRLRRRLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRRLLL) (hr.symm ▸ cover1RLRRLRRRLLR)

private def cover1RLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (3) false)))
            (Tree.witness (-25000000 / 319601) true))
          (Tree.witness (-192 / 5) true))))
    (Tree.witness (-32) true))

private theorem cover1RLRRLRRRLR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1RLRRLRRRLRTree (by decide +kernel)


private theorem cover1RLRRLRRRL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRRLL) (hr.symm ▸ cover1RLRRLRRRLR)

private def cover1RLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 5) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 59) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (192 / 59) false))
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (96 / 31) false))))
                (Tree.witness (192 / 59) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (16 / 5) false)
                          (Tree.witness (-1) true))
                        (Tree.witness (-1) true))
                      (Tree.witness (192 / 59) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (96 / 31) false)
                            (Tree.witness (5 / 32) false))
                          (Tree.witness (-1) true))
                        (Tree.witness (-1) true))
                      (Tree.witness (96 / 31) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 31) false)
                          (Tree.witness (-1) true))
                        (Tree.witness (-1) true)))
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (3) false)
                            (Tree.split
                              (Tree.witness (-1) true)
                              (Tree.witness (64 / 21) false)))
                          (Tree.witness (-1) true))
                        (Tree.witness (-1) true)))))
                (Tree.split
                  (Tree.witness (192 / 59) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (192 / 65) false))))
        (Tree.witness (96 / 29) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover1RLRRLRRRRL : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1RLRRLRRRRLTree (by decide +kernel)

private def cover1RLRRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-179 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.witness (192 / 61) false))
                (Tree.witness (-64 / 3) true)))
            (Tree.witness (96 / 29) false)))
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 61) false)
              (Tree.witness (-15 / 16) true))
            (Tree.witness (96 / 31) false))))
      (Tree.witness (-47 / 48) true))
    (Tree.witness (-179 / 192) true))

private theorem cover1RLRRLRRRRRLL : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover1RLRRLRRRRRLLTree (by decide +kernel)

private def cover1RLRRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (-43 / 48) true)))
                (Tree.split
                  (Tree.witness (-23 / 24) true)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (-179 / 192) true))))
              (Tree.witness (-185 / 192) true))
            (Tree.witness (-181 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 31) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-7 / 8) true)
                          (Tree.split
                            (Tree.witness (-192 / 7) true)
                            (Tree.witness (-55 / 64) true)))
                        (Tree.witness (-32) true)))
                    (Tree.witness (96 / 31) false))
                  (Tree.witness (192 / 65) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-27 / 32) true)
                        (Tree.split
                          (Tree.witness (-57 / 64) true)
                          (Tree.witness (-29 / 48) true)))
                      (Tree.witness (-11 / 12) true))
                    (Tree.witness (-173 / 192) true)))
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (-89 / 96) true)))))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-15 / 16) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 5) true)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (-85 / 96) true)
        (Tree.witness (-23 / 24) true))))

private theorem cover1RLRRLRRRRRLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) 0 cover1RLRRLRRRRRLRTree (by decide +kernel)


private theorem cover1RLRRLRRRRRL : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRRRRLL) (hr.symm ▸ cover1RLRRLRRRRRLR)

private def cover1RLRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 7) true)
                  (Tree.split
                    (Tree.witness (-47 / 48) true)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-1) true))
              (Tree.witness (-95 / 96) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (32 / 11) false))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (-1) true))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-32) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-1) true))))

private theorem cover1RLRRLRRRRRR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 3 cover1RLRRLRRRRRRTree (by decide +kernel)


private theorem cover1RLRRLRRRRR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRRRRRL) (hr.symm ▸ cover1RLRRLRRRRRR)


private theorem cover1RLRRLRRRR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRRRRL) (hr.symm ▸ cover1RLRRLRRRRR)


private theorem cover1RLRRLRRR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRRRL) (hr.symm ▸ cover1RLRRLRRRR)


private theorem cover1RLRRLRR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRRL) (hr.symm ▸ cover1RLRRLRRR)

public theorem cover1RLRRLRR_checked : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := cover1RLRRLRR
private def cover3RLLRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 96) true)
    (Tree.witness (-64 / 3) true))

private theorem cover3RLLRLRLRLLLLL : Exterior false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLL_checked : Exterior false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLL
private def cover3RLLRLRLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 11) true)
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.witness (1 / 6) false))))
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-64 / 3) true)))
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (-59 / 192) true))
              (Tree.witness (-64 / 3) true))))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.witness (-59 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (64 / 21) false))
        (Tree.witness (1 / 6) false))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 21) false)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (64 / 21) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-24) true)
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (64 / 21) false)))
                      (Tree.witness (-64 / 3) true))
                    (Tree.witness (3) false))
                  (Tree.witness (64 / 21) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.split
                        (Tree.witness (-24) true)
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (31 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3) false)
                      (Tree.witness (-24) true))
                    (Tree.witness (64 / 21) false)))))
            (Tree.witness (3) false)))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (17 / 96) false)))
                (Tree.witness (5 / 32) false)))
            (Tree.witness (5 / 32) false))))))

private theorem cover3RLLRLRLRLLLLRLLL : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 cover3RLLRLRLRLLLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-64 / 3) true)))
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.witness (64 / 21) false)
      (Tree.split
        (Tree.witness (64 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 65) false)
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (3) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRLLR : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRLL : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRLLR)

private def cover3RLLRLRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.witness (-19 / 64) true))

private theorem cover3RLLRLRLRLLLLRLR : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRL : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRLR)

public theorem cover3RLLRLRLRLLLLRL_checked : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRL
private def cover3RLLRLRLRLLLLRRRRRRLRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRLRL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (48 / 17) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-192 / 5) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.split
                    (Tree.witness (64 / 23) false)
                    (Tree.witness (-192 / 5) true)))
                (Tree.witness (-48) true)))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-48) true))))
              (Tree.witness (-5 / 16) true))))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.witness (-31901933 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-48) true)))
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-48) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLL : Exterior false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (48 / 17) false))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLRRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (48 / 17) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-48) true))
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (5 / 32) false))))
            (Tree.witness (64 / 23) false)))
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-48) true)))
                (Tree.witness (-48) true)))
            (Tree.witness (-48) true))))
      (Tree.split
        (Tree.witness (48 / 17) false)
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (64 / 23) false))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.witness (5 / 32) false)))))
              (Tree.witness (64 / 23) false))
            (Tree.witness (48 / 17) false)))))
    (Tree.witness (64 / 23) false))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLRRLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 23) false)))
              (Tree.witness (-48) true))
            (Tree.witness (64 / 23) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.witness (5 / 32) false))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (64 / 23) false))
                  (Tree.witness (-48) true))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 23) false)))
              (Tree.witness (-48) true))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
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
            (Tree.witness (64 / 23) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (64 / 23) false))))
            (Tree.witness (64 / 23) false))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-48) true)))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 23) false)))
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (96 / 35) false))))))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (64 / 23) false)))))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.witness (-25000000 / 319601) true))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.witness (48 / 17) false))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-192 / 5) true)))
            (Tree.witness (-48) true)))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (48 / 17) false)
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (64 / 23) false))
                  (Tree.witness (64 / 23) false)))))
          (Tree.witness (64 / 23) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (-48) true)))))
              (Tree.witness (-48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (64 / 23) false)
                        (Tree.witness (7642543 / 50000000) false)))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (48 / 17) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 23) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-48) true))
                        (Tree.witness (7642543 / 50000000) false))))
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (64 / 23) false)))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48) true)
                        (Tree.witness (5 / 32) false))
                      (Tree.witness (-48) true))
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.split
                        (Tree.witness (64 / 23) false)
                        (Tree.witness (7642543 / 50000000) false))))))))
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.witness (64 / 23) false))))
      (Tree.split
        (Tree.witness (-48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 19) false)
                (Tree.split
                  (Tree.witness (-48 / 19) false)
                  (Tree.split
                    (Tree.witness (-48 / 19) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 19) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-48) true)))
                      (Tree.witness (-258869541 / 100000000) false)))))
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.witness (-48) true)))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (45 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.witness (64 / 23) false)
      (Tree.witness (-48) true)))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (45 / 64), (23 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48) true)
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.witness (-48) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-48) true)))
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (64 / 23) false)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-48) true)))))))
          (Tree.witness (-48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 23) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (64 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 23) false)
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-48) true))
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (64 / 23) false)
                    (Tree.witness (5 / 32) false))))
              (Tree.witness (64 / 23) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (96 / 35) false))))
                (Tree.witness (64 / 23) false)))))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-48) true))))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-48 / 19) false)
                (Tree.witness (5 / 32) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48) true)
                        (Tree.witness (64 / 23) false))
                      (Tree.witness (-48) true))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-48) true)
                        (Tree.witness (64 / 23) false))))
                  (Tree.witness (-48 / 19) false)))
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-48 / 19) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-48 / 19) false)))
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (64 / 23) false)))
                  (Tree.witness (-48 / 19) false)))))
          (Tree.witness (-258869541 / 100000000) false))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-48) true)))
          (Tree.witness (-25000000 / 319601) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-48 / 19) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-64 / 25) false))))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRLTree : Tree :=
  (Tree.witness (-48) true)

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 23) false)
          (Tree.witness (-48) true))
        (Tree.witness (64 / 23) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (64 / 23) false))
              (Tree.witness (64 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-48) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.witness (-48) true))
                (Tree.witness (64 / 23) false))))
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-48) true)))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-64) true)))
                  (Tree.witness (-48) true))))))
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (64 / 23) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (64 / 23) false))))
                (Tree.witness (64 / 23) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (96 / 35) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (-64) true))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.witness (96 / 35) false))
            (Tree.witness (64 / 23) false)))
        (Tree.witness (-48 / 19) false)))
    (Tree.witness (-48) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-105 / 128), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-105 / 128), (45 / 64), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (64 / 23) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 25) false)
                      (Tree.witness (96 / 35) false))
                    (Tree.witness (64 / 23) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 25) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.split
                      (Tree.witness (-64 / 25) false)
                      (Tree.witness (64 / 23) false))))))
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.witness (64 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48) true))))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-64 / 25) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64) true)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-48 / 19) false))
                      (Tree.witness (5 / 32) false)))
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-64) true)))
                    (Tree.witness (-64) true)))
                (Tree.witness (-48) true))
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 35) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-64 / 25) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-64 / 25) false)))
                    (Tree.witness (96 / 35) false)))))))
        (Tree.witness (-64 / 25) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-64) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-105 / 128), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-105 / 128), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-105 / 128), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-105 / 128), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-53 / 64), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-53 / 64), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLRRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (-25000000 / 319601) true)))

private theorem cover3RLLRLRLRLLLLRRRRRRLRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLRR)

public theorem cover3RLLRLRLRLLLLRRRRRRLR_checked : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRLR
private def cover3RLLRLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (16 / 5) false))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.split
            (Tree.witness (3) false)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLLTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLL_checked : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLL
private def cover3RLLRLRLRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 21) false)
              (Tree.split
                (Tree.witness (3) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 21) false))))
            (Tree.witness (96 / 31) false)))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (32 / 11) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 11) false)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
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
                          (Tree.witness (192 / 65) false))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))))
    (Tree.witness (-192 / 191) true))

private theorem cover3RLLRLRLRRLLLLRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 cover3RLLRLRLRRLLLLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRLRLLTree : Tree :=
  (Tree.witness (192 / 65) false)

private theorem cover3RLLRLRLRRLLLLRLRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (32 / 11) false))))
        (Tree.witness (3) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.split
                    (Tree.witness (32 / 11) false)
                    (Tree.split
                      (Tree.witness (-96 / 95) true)
                      (Tree.witness (192 / 65) false))))
                (Tree.witness (192 / 65) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 11) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (32 / 11) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 63) true)
                      (Tree.witness (192 / 67) false))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 17) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-96 / 95) true)
                              (Tree.witness (192 / 67) false))
                            (Tree.split
                              (Tree.witness (7642543 / 50000000) false)
                              (Tree.witness (48 / 17) false))))
                        (Tree.witness (192 / 67) false)))))
                (Tree.split
                  (Tree.witness (192 / 65) false)
                  (Tree.witness (-192 / 191) true)))
              (Tree.witness (192 / 67) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 191) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 11) false)
                  (Tree.witness (-32 / 13) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 17) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 67) false)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (192 / 67) false)
                                  (Tree.witness (-64 / 63) true))
                                (Tree.witness (-64 / 63) true))
                              (Tree.witness (192 / 67) false)))
                          (Tree.witness (-192 / 187) true))
                        (Tree.witness (-48 / 47) true))
                      (Tree.witness (192 / 67) false)))
                  (Tree.witness (-192 / 77) false))
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-1) true))))))
        (Tree.split
          (Tree.witness (192 / 65) false)
          (Tree.witness (-1) true)))
      (Tree.witness (48 / 17) false)))

private theorem cover3RLLRLRLRRLLLLRLRLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRLRLR)

private def cover3RLLRLRLRRLLLLRLRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLLLRLRR : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRLRR)


private theorem cover3RLLRLRLRRLLLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRLR)

public theorem cover3RLLRLRLRRLLLLRL_checked : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRL
private def cover3RLLRLRLRRLLLLRRRLRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false))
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
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (-64 / 25) false)
                              (Tree.witness (7642543 / 50000000) false)))
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-258869541 / 100000000) false))))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 35) false)
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (96 / 35) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (96 / 35) false))
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-64 / 25) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 35) false)
                        (Tree.witness (-64 / 25) false))
                      (Tree.witness (2169851 / 800000) false)))))
              (Tree.witness (96 / 35) false)))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (2169851 / 800000) false))
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-64 / 25) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.witness (96 / 35) false)
                          (Tree.witness (7642543 / 50000000) false)))))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLLLLRTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.witness (2169851 / 800000) false))))
                  (Tree.witness (-258869541 / 100000000) false))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-258869541 / 100000000) false))))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-258869541 / 100000000) false)))))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-258869541 / 100000000) false))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 35) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-192 / 187) true))))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLLR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-64 / 25) false)
                              (Tree.witness (2169851 / 800000) false))
                            (Tree.witness (2169851 / 800000) false))))
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 35) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-64 / 25) false)
                              (Tree.witness (7642543 / 50000000) false))
                            (Tree.witness (96 / 35) false))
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
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (7642543 / 50000000) false))))
                    (Tree.witness (2169851 / 800000) false))))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (7642543 / 50000000) false))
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
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (7642543 / 50000000) false)
                              (Tree.witness (-258869541 / 100000000) false))
                            (Tree.witness (7642543 / 50000000) false))
                          (Tree.witness (2169851 / 800000) false))
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (7642543 / 50000000) false)
                              (Tree.split
                                (Tree.witness (96 / 35) false)
                                (Tree.witness (7642543 / 50000000) false)))
                            (Tree.witness (7642543 / 50000000) false)))))
                    (Tree.witness (96 / 35) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (7642543 / 50000000) false)
                              (Tree.split
                                (Tree.witness (2169851 / 800000) false)
                                (Tree.witness (7642543 / 50000000) false)))
                            (Tree.witness (7642543 / 50000000) false))
                          (Tree.witness (2169851 / 800000) false))
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (2169851 / 800000) false))))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (2169851 / 800000) false))))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false)))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (2169851 / 800000) false))))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false)))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (96 / 35) false))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-258869541 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (2169851 / 800000) false))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-258869541 / 100000000) false)))))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false))))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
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
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (2169851 / 800000) false)))))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLR : Exterior false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (2169851 / 800000) false))))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          Tree.localLeaf)))
                    (Tree.witness (2169851 / 800000) false))))
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          Tree.localLeaf))
                      (Tree.witness (-258869541 / 100000000) false))))))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-258869541 / 100000000) false)))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRR : Exterior false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLRR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (2169851 / 800000) false))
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
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLRR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRLR)

public theorem cover3RLLRLRLRRLLLLRRRLRRRLRL_checked : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLRL

end CFM.Five.PhaseCover
