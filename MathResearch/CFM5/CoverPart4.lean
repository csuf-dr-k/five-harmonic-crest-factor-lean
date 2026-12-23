module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1RLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.witness (-109 / 192) true))
        (Tree.witness (-113 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-125 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.witness (17 / 96) false)))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (1 / 6) false)))

private theorem cover1RLLLLLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 cover1RLLLLLLTree (by decide +kernel)

private def cover1RLLLLLRLTree : Tree :=
  (Tree.witness (-43 / 64) true)

private theorem cover1RLLLLLRL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover1RLLLLLRLTree (by decide +kernel)

private def cover1RLLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 7) true)
          (Tree.split
            (Tree.witness (-64 / 17) true)
            (Tree.witness (41 / 192) false)))
        (Tree.witness (-48 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.witness (13 / 64) false)))
        (Tree.witness (-96 / 25) true)))
    (Tree.split
      (Tree.witness (192 / 17) false)
      (Tree.witness (-113 / 192) true)))

private theorem cover1RLLLLLRRLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover1RLLLLLRRLLLLTree (by decide +kernel)

private def cover1RLLLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) false)
                  (Tree.witness (13 / 64) false))
                (Tree.witness (3 / 16) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 23) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (8) false)))
                (Tree.witness (35 / 192) false)))
            (Tree.witness (192 / 23) false))
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.witness (-192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4) true)
                      (Tree.witness (192 / 25) false))
                    (Tree.witness (-192 / 47) true))
                  (Tree.witness (-64 / 15) true))
                (Tree.witness (192 / 23) false)))))
        (Tree.witness (64 / 7) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (96 / 13) false))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 13) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-48 / 11) true)
                      (Tree.witness (-31901933 / 100000000) true))))
                (Tree.witness (8) false))
              (Tree.witness (-31901933 / 100000000) true))))
        (Tree.witness (192 / 25) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 23) true)
        (Tree.witness (64 / 7) false))
      (Tree.witness (64 / 9) false)))

private theorem cover1RLLLLLRRLLLRLL : Exterior true false (⟨(0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover1RLLLLLRRLLLRLLTree (by decide +kernel)

private def cover1RLLLLLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (8) false))
                (Tree.witness (3 / 16) false)))))
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.witness (-192 / 47) true)
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (35 / 192) false)))))
      (Tree.witness (3 / 16) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (96 / 13) false)
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-31901933 / 100000000) true)))))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (-73 / 192) true))
      (Tree.witness (1 / 6) false)))

private theorem cover1RLLLLLRRLLLRLRL : Exterior true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) 3 cover1RLLLLLRRLLLRLRLTree (by decide +kernel)

private def cover1RLLLLLRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 23) true)
      (Tree.split
        (Tree.witness (192 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (8) false)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-64 / 15) true)))
              (Tree.witness (35 / 192) false)))
          (Tree.witness (-64 / 15) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 43) true)
              (Tree.witness (96 / 13) false))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (48 / 7) false)))
          (Tree.split
            (Tree.witness (-64 / 15) true)
            (Tree.split
              (Tree.witness (-192 / 41) true)
              (Tree.witness (64 / 9) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 11) true)
                    (Tree.witness (-71 / 192) true))
                  (Tree.witness (-192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 43) true)
                    (Tree.witness (-5 / 12) true))
                  (Tree.witness (-192 / 43) true))))
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.witness (-48 / 11) true)
            (Tree.split
              (Tree.witness (-32 / 7) true)
              (Tree.split
                (Tree.witness (48 / 7) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 7) true)
                    (Tree.witness (-25 / 64) true))
                  (Tree.witness (-192 / 41) true)))))))
      (Tree.witness (48 / 7) false)))

private theorem cover1RLLLLLRRLLLRLRR : Exterior true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover1RLLLLLRRLLLRLRRTree (by decide +kernel)


private theorem cover1RLLLLLRRLLLRLR : Exterior true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLLRRLLLRLRL) (hr.symm ▸ cover1RLLLLLRRLLLRLRR)


private theorem cover1RLLLLLRRLLLRL : Exterior true false (⟨(0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover1RLLLLLRRLLLRLL) (hr.symm ▸ cover1RLLLLLRRLLLRLR)

private def cover1RLLLLLRRLLLRRTree : Tree :=
  (Tree.witness (192 / 25) false)

private theorem cover1RLLLLLRRLLLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover1RLLLLLRRLLLRRTree (by decide +kernel)


private theorem cover1RLLLLLRRLLLR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLLLRRLLLRL) (hr.symm ▸ cover1RLLLLLRRLLLRR)


private theorem cover1RLLLLLRRLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover1RLLLLLRRLLLL) (hr.symm ▸ cover1RLLLLLRRLLLR)

private def cover1RLLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 47) true)
            (Tree.witness (64 / 9) false))
          (Tree.split
            (Tree.witness (-64 / 15) true)
            (Tree.witness (32 / 5) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 23) true)
            (Tree.split
              (Tree.witness (-32 / 7) true)
              (Tree.witness (64 / 9) false)))
          (Tree.witness (-192 / 41) true)))
      (Tree.witness (64 / 9) false)))

private theorem cover1RLLLLLRRLLR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 3 cover1RLLLLLRRLLRTree (by decide +kernel)


private theorem cover1RLLLLLRRLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLLRRLLL) (hr.symm ▸ cover1RLLLLLRRLLR)

private def cover1RLLLLLRRLRLLTree : Tree :=
  (Tree.witness (-59 / 96) true)

private theorem cover1RLLLLLRRLRLL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover1RLLLLLRRLRLLTree (by decide +kernel)

private def cover1RLLLLLRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 64) true)
    (Tree.witness (-23 / 48) true))

private theorem cover1RLLLLLRRLRLRLLL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) 3 cover1RLLLLLRRLRLRLLLTree (by decide +kernel)

private def cover1RLLLLLRRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-107 / 192) true)
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-41 / 64) true)))

private theorem cover1RLLLLLRRLRLRLLRL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover1RLLLLLRRLRLRLLRLTree (by decide +kernel)

private def cover1RLLLLLRRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 43) true)
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-192 / 43) true))
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.witness (-32 / 7) true))))
        (Tree.witness (-83 / 192) true))
      (Tree.split
        (Tree.witness (-48 / 11) true)
        (Tree.split
          (Tree.witness (-32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (-192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.witness (-43 / 96) true))
              (Tree.witness (-192 / 41) true))))))
    (Tree.split
      (Tree.witness (-47 / 96) true)
      (Tree.split
        (Tree.witness (-192 / 43) true)
        (Tree.split
          (Tree.witness (-192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-192 / 41) true))
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (-24 / 5) true)))))))

private theorem cover1RLLLLLRRLRLRLLRRL : Exterior true false (⟨(0), (1 / 16), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 16), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) 1 cover1RLLLLLRRLRLRLLRRLTree (by decide +kernel)

private def cover1RLLLLLRRLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 7) false)
                    (Tree.split
                      (Tree.witness (-31 / 64) true)
                      (Tree.witness (-32 / 7) true)))
                  (Tree.witness (1 / 6) false))))
            (Tree.witness (-95 / 192) true))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 41) true)
          (Tree.witness (64 / 9) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 5) true)
                  (Tree.witness (192 / 29) false))
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.witness (-192 / 41) true)
                (Tree.witness (192 / 31) false))))
          (Tree.witness (48 / 7) false))))
    (Tree.split
      (Tree.witness (-25 / 48) true)
      (Tree.split
        (Tree.witness (-37 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 41) true)
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.split
                    (Tree.witness (32 / 5) false)
                    (Tree.split
                      (Tree.witness (-101 / 192) true)
                      (Tree.witness (-64 / 13) true))))))
            (Tree.witness (-101 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (192 / 29) false))
            (Tree.witness (-109 / 192) true))))))

private theorem cover1RLLLLLRRLRLRLLRRR : Exterior true false (⟨(1 / 16), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound true false (⟨(1 / 16), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) 1 cover1RLLLLLRRLRLRLLRRRTree (by decide +kernel)


private theorem cover1RLLLLLRRLRLRLLRR : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) 0 = (⟨(0), (1 / 16), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) 0 = (⟨(1 / 16), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLLLRRLRLRLLRRL) (hr.symm ▸ cover1RLLLLLRRLRLRLLRRR)


private theorem cover1RLLLLLRRLRLRLLR : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover1RLLLLLRRLRLRLLRL) (hr.symm ▸ cover1RLLLLLRRLRLRLLRR)


private theorem cover1RLLLLLRRLRLRLL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLLRRLRLRLLL) (hr.symm ▸ cover1RLLLLLRRLRLRLLR)

private def cover1RLLLLLRRLRLRLRTree : Tree :=
  (Tree.witness (-25 / 48) true)

private theorem cover1RLLLLLRRLRLRLR : Exterior true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover1RLLLLLRRLRLRLRTree (by decide +kernel)


private theorem cover1RLLLLLRRLRLRL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover1RLLLLLRRLRLRLL) (hr.symm ▸ cover1RLLLLLRRLRLRLR)

private def cover1RLLLLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) false)
            (Tree.witness (11 / 64) false))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.witness (-109 / 192) true))

private theorem cover1RLLLLLRRLRLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover1RLLLLLRRLRLRRTree (by decide +kernel)


private theorem cover1RLLLLLRRLRLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLLLRRLRLRL) (hr.symm ▸ cover1RLLLLLRRLRLRR)


private theorem cover1RLLLLLRRLRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover1RLLLLLRRLRLL) (hr.symm ▸ cover1RLLLLLRRLRLR)

private def cover1RLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 15) true)
            (Tree.split
              (Tree.witness (-32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 43) true)
                    (Tree.witness (32 / 5) false))
                  (Tree.witness (-192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-24 / 5) true)
                      (Tree.split
                        (Tree.witness (192 / 29) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-31 / 48) true)
                            (Tree.split
                              (Tree.witness (-96 / 19) true)
                              (Tree.witness (-19 / 32) true)))
                          (Tree.witness (-64 / 13) true)))))
                  (Tree.witness (-24 / 5) true)))))
          (Tree.witness (-192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-24 / 5) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.witness (192 / 29) false))
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.witness (6) false)))
        (Tree.witness (-2 / 3) true))))

private theorem cover1RLLLLLRRLRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 3 cover1RLLLLLRRLRRTree (by decide +kernel)


private theorem cover1RLLLLLRRLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLLRRLRL) (hr.symm ▸ cover1RLLLLLRRLRR)


private theorem cover1RLLLLLRRL : Exterior true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover1RLLLLLRRLL) (hr.symm ▸ cover1RLLLLLRRLR)

private def cover1RLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (8) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 25) false)
            (Tree.witness (-71 / 96) true))
          (Tree.witness (8) false)))))

private theorem cover1RLLLLLRRR : Exterior true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover1RLLLLLRRRTree (by decide +kernel)


private theorem cover1RLLLLLRR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLLLRRL) (hr.symm ▸ cover1RLLLLLRRR)


private theorem cover1RLLLLLR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1RLLLLLRL) (hr.symm ▸ cover1RLLLLLRR)


private theorem cover1RLLLLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1RLLLLLL) (hr.symm ▸ cover1RLLLLLR)

private def cover1RLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-43 / 64) true)
      (Tree.split
        (Tree.witness (-33 / 64) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-53 / 96) true))))
    (Tree.witness (-113 / 192) true))

private theorem cover1RLLLLR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1RLLLLRTree (by decide +kernel)


private theorem cover1RLLLL : Exterior true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1RLLLLL) (hr.symm ▸ cover1RLLLLR)

private def cover1RLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-23 / 32) true)))
          (Tree.witness (192 / 5) false))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (12) false)))
      (Tree.split
        (Tree.witness (-67 / 96) true)
        (Tree.witness (64 / 7) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (96 / 7) false))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.witness (1 / 48) false))))))
      (Tree.split
        (Tree.witness (-13 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-163 / 192) true))
            (Tree.witness (-163 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) false)
              (Tree.witness (-163 / 192) true))
            (Tree.witness (-163 / 192) true))))))

private theorem cover1RLLLR : Exterior true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RLLLRTree (by decide +kernel)


private theorem cover1RLLL : Exterior true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1RLLLL) (hr.symm ▸ cover1RLLLR)

private def cover1RLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.witness (1 / 12) false))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover1RLLRLLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 cover1RLLRLLLTree (by decide +kernel)

private def cover1RLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (6) false)
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (64 / 11) false))
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.split
                  (Tree.witness (48 / 7) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (32 / 5) false))))
              (Tree.witness (-31901933 / 100000000) true))))
        (Tree.split
          (Tree.witness (32 / 5) false)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (192 / 31) false))))
      (Tree.witness (-31901933 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (6) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-24 / 5) true)
                        (Tree.witness (32 / 5) false))
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (64 / 11) false)))
                (Tree.witness (192 / 29) false))
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (6) false)))
            (Tree.witness (192 / 35) false)))
        (Tree.witness (32 / 5) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (96 / 19) false))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (192 / 41) false)))
        (Tree.witness (16 / 3) false))))

private theorem cover1RLLRLLRLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover1RLLRLLRLLLTree (by decide +kernel)

private def cover1RLLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 96) true)
                      (Tree.witness (192 / 29) false))
                    (Tree.witness (-31901933 / 100000000) true)))
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (-49 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (192 / 31) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (-103 / 192) true)))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover1RLLRLLRLLRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) 3 cover1RLLRLLRLLRLTree (by decide +kernel)

private def cover1RLLRLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 5) true)
                (Tree.split
                  (Tree.witness (6) false)
                  (Tree.witness (-192 / 37) true)))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-16 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 19) true)
              (Tree.witness (-83 / 192) true))
            (Tree.witness (-192 / 37) true)))
        (Tree.split
          (Tree.witness (6) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 13) true)
                        (Tree.witness (192 / 31) false))
                      (Tree.witness (-85 / 192) true))
                    (Tree.witness (-16 / 3) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 13) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-49 / 96) true)
                            (Tree.witness (-96 / 19) true))
                          (Tree.witness (-25 / 48) true)))
                      (Tree.witness (-23 / 48) true))
                    (Tree.witness (-16 / 3) true)))
                (Tree.witness (6) false))
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (192 / 31) false))
              (Tree.witness (192 / 35) false)))))
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 35) false)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (192 / 37) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 19) true)
        (Tree.witness (192 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-64 / 11) true)))
        (Tree.witness (16 / 3) false))))

private theorem cover1RLLRLLRLLRRLLL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 2 cover1RLLRLLRLLRRLLLTree (by decide +kernel)

private def cover1RLLRLLRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 37) true)
            (Tree.witness (-15 / 32) true))
          (Tree.witness (-16 / 3) true))
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.witness (-192 / 35) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (-16 / 3) true))
                (Tree.witness (-53 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 37) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 11) false)
                        (Tree.witness (-53 / 96) true))
                      (Tree.witness (6) false))))
                (Tree.witness (-19 / 32) true)))
            (Tree.witness (-95 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 19) true)
                    (Tree.witness (96 / 17) false))
                  (Tree.witness (-192 / 37) true))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-192 / 37) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (-15 / 32) true))
                  (Tree.witness (-16 / 3) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (-97 / 192) true))
                  (Tree.witness (-192 / 35) true)))
              (Tree.split
                (Tree.witness (96 / 17) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-35 / 64) true)
                          (Tree.witness (-192 / 35) true))
                        (Tree.witness (-55 / 96) true))
                      (Tree.witness (-13 / 24) true))
                    (Tree.witness (-101 / 192) true))
                  (Tree.split
                    (Tree.witness (-192 / 35) true)
                    (Tree.witness (192 / 37) false)))))))
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (-192 / 35) true))
                (Tree.witness (-7 / 12) true))
              (Tree.witness (-13 / 24) true))))))
    (Tree.witness (-7 / 16) true))

private theorem cover1RLLRLLRLLRRLLRL : Exterior true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 8), (0), (1 / 4)⟩ : Box) 3 cover1RLLRLLRLLRRLLRLTree (by decide +kernel)

private def cover1RLLRLLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 17) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.witness (-83 / 192) true))
          (Tree.witness (-96 / 17) true))
        (Tree.witness (-192 / 31) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.witness (16 / 3) false))
            (Tree.witness (-79 / 192) true))
          (Tree.witness (64 / 13) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 11) true)
                      (Tree.witness (16 / 3) false))
                    (Tree.witness (-95 / 192) true))
                  (Tree.witness (-192 / 31) true))
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (-192 / 31) true))))
            (Tree.witness (-89 / 192) true))
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.split
                (Tree.witness (96 / 19) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 31) true)
                    (Tree.witness (-91 / 192) true))
                  (Tree.witness (-192 / 31) true)))))))))

private theorem cover1RLLRLLRLLRRLLRR : Exterior true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 8), (0), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 8), (0), (0), (1 / 4)⟩ : Box) 3 cover1RLLRLLRLLRRLLRRTree (by decide +kernel)


private theorem cover1RLLRLLRLLRRLLR : Exterior true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 8), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover1RLLRLLRLLRRLLRL) (hr.symm ▸ cover1RLLRLLRLLRRLLRR)


private theorem cover1RLLRLLRLLRRLL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover1RLLRLLRLLRRLLL) (hr.symm ▸ cover1RLLRLLRLLRRLLR)

private def cover1RLLRLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 11) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (-101 / 192) true))
              (Tree.witness (64 / 11) false))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (64 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (192 / 35) false))
            (Tree.witness (-53 / 96) true))
          (Tree.witness (16 / 3) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) false)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-96 / 17) true)
                  (Tree.witness (-137 / 192) true)))))
          (Tree.witness (64 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) false)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (192 / 37) false)))
                  (Tree.witness (192 / 35) false))
                (Tree.witness (64 / 13) false))
              (Tree.witness (192 / 37) false)))
          (Tree.witness (96 / 17) false)))))

private theorem cover1RLLRLLRLLRRLR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 1 cover1RLLRLLRLLRRLRTree (by decide +kernel)


private theorem cover1RLLRLLRLLRRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover1RLLRLLRLLRRLL) (hr.symm ▸ cover1RLLRLLRLLRRLR)

private def cover1RLLRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (96 / 19) false))
          (Tree.witness (-31901933 / 100000000) true)))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (96 / 19) false))
      (Tree.split
        (Tree.witness (-101 / 192) true)
        (Tree.split
          (Tree.witness (192 / 41) false)
          (Tree.witness (-95 / 192) true)))))

private theorem cover1RLLRLLRLLRRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) 0 cover1RLLRLLRLLRRRTree (by decide +kernel)


private theorem cover1RLLRLLRLLRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLLRLLRLLRRL) (hr.symm ▸ cover1RLLRLLRLLRRR)


private theorem cover1RLLRLLRLLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLLRLLRLLRL) (hr.symm ▸ cover1RLLRLLRLLRR)


private theorem cover1RLLRLLRLL : Exterior true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLLRLLRLLL) (hr.symm ▸ cover1RLLRLLRLLR)

private def cover1RLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 25) false)
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.witness (48 / 7) false)))
      (Tree.witness (192 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-83 / 192) true))
      (Tree.witness (64 / 13) false)))

private theorem cover1RLLRLLRLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1RLLRLLRLRTree (by decide +kernel)


private theorem cover1RLLRLLRL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLLRLLRLL) (hr.symm ▸ cover1RLLRLLRLR)

private def cover1RLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (96 / 19) false)
          (Tree.witness (-23 / 48) true)))
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.witness (64 / 13) false))
          (Tree.witness (-35 / 64) true)))))

private theorem cover1RLLRLLRR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover1RLLRLLRRTree (by decide +kernel)


private theorem cover1RLLRLLR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLRLLRL) (hr.symm ▸ cover1RLLRLLRR)


private theorem cover1RLLRLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLLRLLL) (hr.symm ▸ cover1RLLRLLR)

private def cover1RLLRLRLTree : Tree :=
  (Tree.witness (-31 / 64) true)

private theorem cover1RLLRLRL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 cover1RLLRLRLTree (by decide +kernel)

private def cover1RLLRLRRLLLLTree : Tree :=
  (Tree.witness (-13 / 24) true)

private theorem cover1RLLRLRRLLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) 3 cover1RLLRLRRLLLLTree (by decide +kernel)

private def cover1RLLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.witness (-21 / 32) true))
          (Tree.split
            (Tree.witness (-192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 31) true)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-103 / 192) true))
                (Tree.split
                  (Tree.witness (-6) true)
                  (Tree.split
                    (Tree.witness (-192 / 31) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 31) true)
                          (Tree.witness (-49 / 96) true))
                        (Tree.witness (-32 / 5) true))
                      (Tree.split
                        (Tree.witness (-37 / 64) true)
                        (Tree.witness (-32 / 5) true))))))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.split
                    (Tree.witness (-32 / 5) true)
                    (Tree.witness (-59 / 96) true))))))))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-23 / 32) true)
                          (Tree.split
                            (Tree.witness (-192 / 31) true)
                            (Tree.witness (-43 / 64) true)))
                        (Tree.witness (-6) true))
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-67 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) false)
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.split
                          (Tree.witness (-2 / 3) true)
                          (Tree.split
                            (Tree.witness (-192 / 29) true)
                            (Tree.witness (192 / 41) false)))))
                    (Tree.witness (64 / 13) false))))
              (Tree.witness (-21 / 32) true))
            (Tree.split
              (Tree.witness (192 / 37) false)
              (Tree.witness (-133 / 192) true)))))
      (Tree.witness (-127 / 192) true)))

private theorem cover1RLLRLRRLLLRL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) 0 cover1RLLRLRRLLLRLTree (by decide +kernel)

private def cover1RLLRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-89 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (24 / 5) false))
                  (Tree.witness (-13 / 24) true)))
              (Tree.witness (-29 / 48) true))
            (Tree.split
              (Tree.witness (24 / 5) false)
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (-9 / 16) true)))
      (Tree.witness (-121 / 192) true)))

private theorem cover1RLLRLRRLLLRR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) 0 cover1RLLRLRRLLLRRTree (by decide +kernel)


private theorem cover1RLLRLRRLLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLLRLRRLLLRL) (hr.symm ▸ cover1RLLRLRRLLLRR)


private theorem cover1RLLRLRRLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLLRLRRLLLL) (hr.symm ▸ cover1RLLRLRRLLLR)

private def cover1RLLRLRRLLRTree : Tree :=
  (Tree.witness (-113 / 192) true)

private theorem cover1RLLRLRRLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover1RLLRLRRLLRTree (by decide +kernel)


private theorem cover1RLLRLRRLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLLRLRRLLL) (hr.symm ▸ cover1RLLRLRRLLR)

private def cover1RLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 12) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (192 / 31) false)
            (Tree.witness (-71 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (192 / 43) false))
            (Tree.witness (-31 / 48) true))
          (Tree.split
            (Tree.witness (192 / 37) false)
            (Tree.witness (-31 / 48) true)))))
    (Tree.witness (-61 / 96) true))

private theorem cover1RLLRLRRLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover1RLLRLRRLRTree (by decide +kernel)


private theorem cover1RLLRLRRL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLLRLRRLL) (hr.symm ▸ cover1RLLRLRRLR)

private def cover1RLLRLRRRTree : Tree :=
  (Tree.witness (-107 / 192) true)

private theorem cover1RLLRLRRR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover1RLLRLRRRTree (by decide +kernel)


private theorem cover1RLLRLRR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLRLRRL) (hr.symm ▸ cover1RLLRLRRR)


private theorem cover1RLLRLR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLLRLRL) (hr.symm ▸ cover1RLLRLRR)


private theorem cover1RLLRL : Exterior true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLLRLL) (hr.symm ▸ cover1RLLRLR)

private def cover1RLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 192) false)
      (Tree.split
        (Tree.witness (6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (24 / 5) false)))
          (Tree.witness (96 / 19) false))))
    (Tree.split
      (Tree.witness (1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.witness (96 / 19) false))
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-2 / 3) true)))
          (Tree.split
            (Tree.witness (192 / 35) false)
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (1 / 192) false)))))
        (Tree.witness (5 / 192) false))))

private theorem cover1RLLRR : Exterior true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover1RLLRRTree (by decide +kernel)


private theorem cover1RLLR : Exterior true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLLRL) (hr.symm ▸ cover1RLLRR)


private theorem cover1RLL : Exterior true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLLL) (hr.symm ▸ cover1RLLR)

public theorem cover1RLL_checked : Exterior true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover1RLL
private def cover3RLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.witness (-96 / 7) true)
                        (Tree.witness (-9 / 32) true)))))
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 85) false)
                  (Tree.witness (-192 / 13) true))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 13) true)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-16 / 7) false))))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.split
                            (Tree.witness (-192 / 13) true)
                            (Tree.witness (5 / 32) false)))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-192 / 85) false))
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-16 / 7) false))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 85) false)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-258869541 / 100000000) false))))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.witness (-1) true)))

private theorem cover3RLLRLRLL : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3RLLRLRLLTree (by decide +kernel)

public theorem cover3RLLRLRLL_checked : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := cover3RLLRLRLL
private def cover3RLLRLRLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-192 / 7) true))))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (5 / 32) false)))))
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
                  (Tree.witness (-32) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-32 / 13) false))))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRL_checked : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := cover3RLLRLRLRLLLLRRRL
private def cover3RLLRLRLRLLLLRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-32) true)))
        (Tree.witness (-192 / 5) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLLL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-192 / 5) true))))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.witness (-32) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-192 / 5) true))))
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
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-192 / 5) true))
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-192 / 5) true)))
            (Tree.witness (-32) true)))
        (Tree.witness (-192 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (48 / 17) false)))
            (Tree.witness (-192 / 5) true)))))
    (Tree.witness (-32) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRL : Exterior false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (192 / 67) false))
              (Tree.witness (192 / 67) false))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (48 / 17) false))))
        (Tree.witness (192 / 67) false))
      (Tree.witness (192 / 67) false))
    (Tree.split
      (Tree.witness (5 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 67) false)
          (Tree.split
            (Tree.witness (48 / 17) false)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (48 / 17) false))))
        (Tree.witness (192 / 67) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLLRLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (-192 / 5) true)))
        (Tree.witness (-32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) false)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (48 / 17) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (48 / 17) false)))))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (192 / 67) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-192 / 5) true))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (192 / 67) false)
                (Tree.split
                  (Tree.witness (48 / 17) false)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (48 / 17) false)))))))))
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.witness (48 / 17) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLLRLLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-192 / 5) true))))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-48) true))))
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
                      (Tree.witness (-192 / 5) true)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (5 / 32) false)))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-192 / 5) true)))
            (Tree.witness (-48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (48 / 17) false))))
        (Tree.witness (-192 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 67) false)
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (2169851 / 800000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-192 / 5) true))
              (Tree.witness (48 / 17) false))
            (Tree.witness (48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (48 / 17) false))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (5 / 32) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (48 / 17) false))
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) false)
                (Tree.witness (-48) true))
              (Tree.witness (48 / 17) false)))))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLLRLLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-19 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-19 / 64), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRLLRLRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (21 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-48) true))
              (Tree.witness (5 / 32) false)))))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (5 / 32) false))
        (Tree.witness (-192 / 5) true))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-48) true))))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLRRL : Exterior false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRLRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.witness (48 / 17) false)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.split
                    (Tree.witness (64 / 23) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48) true))
                      (Tree.witness (7642543 / 50000000) false)))))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-48) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (5 / 32) false)))))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 5) true)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-48) true))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.witness (-48) true)
                          (Tree.witness (7642543 / 50000000) false)))))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (48 / 17) false)
                      (Tree.witness (7642543 / 50000000) false)))))
              (Tree.witness (7642543 / 50000000) false)))))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLLRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRLR)

private def cover3RLLRLRLRLLLLRRRRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-258869541 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 77) false)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-32 / 13) false)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRLLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRRLRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRLLRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 77) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-192 / 5) true))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-32 / 13) false)))
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48 / 19) false)))
                    (Tree.witness (-192 / 5) true)))
                (Tree.witness (-192 / 77) false)))))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.witness (-192 / 5) true))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLLRRLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 19) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-192 / 5) true))))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-192 / 77) false))))
          (Tree.witness (5 / 32) false))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 5) true)
                      (Tree.witness (64 / 23) false))
                    (Tree.witness (48 / 17) false)))
                (Tree.witness (-192 / 5) true)))
            (Tree.witness (-48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.witness (48 / 17) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-48 / 19) false)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-192 / 77) false)))))))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (-48) true)))))
        (Tree.witness (-192 / 77) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLLRRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-55 / 64), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-55 / 64), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRLLRRLRRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRLLRRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (21 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (21 / 32), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48 / 19) false))
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (5 / 32) false)
                            (Tree.witness (64 / 23) false))
                          (Tree.witness (5 / 32) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-48) true)
                              (Tree.split
                                (Tree.witness (7642543 / 50000000) false)
                                (Tree.witness (-48 / 19) false)))
                            (Tree.split
                              (Tree.witness (-192 / 5) true)
                              (Tree.split
                                (Tree.witness (64 / 23) false)
                                (Tree.witness (-48) true))))
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (-48) true)
                              (Tree.split
                                (Tree.witness (5 / 32) false)
                                (Tree.split
                                  (Tree.witness (-48) true)
                                  (Tree.witness (7642543 / 50000000) false)))))))))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-48) true))
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.witness (-48 / 19) false))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRLLRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRLLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-27 / 32), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-27 / 32), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRLL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLLR)

public theorem cover3RLLRLRLRLLLLRRRRRRLL_checked : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRLL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (-31901933 / 100000000) true)))))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-25000000 / 319601) true)))))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-25000000 / 319601) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-25000000 / 319601) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL_checked : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-64) true))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false))))))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false)))))))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLR : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-64) true))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-25000000 / 319601) true)))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-25000000 / 319601) true))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-25000000 / 319601) true))))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLR : Exterior false false (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRLTree : Tree :=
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
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-258869541 / 100000000) false))))
        (Tree.witness (7642543 / 50000000) false)))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (187 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (187 / 256)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25000000 / 319601) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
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
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false)))))))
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
            (Tree.witness (2169851 / 800000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLR : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true))
                  (Tree.witness (7642543 / 50000000) false))))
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
                    (Tree.witness (2169851 / 800000) false))))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false))))))
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.witness (-25000000 / 319601) true)))))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-25000000 / 319601) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRL : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64) true)
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-25000000 / 319601) true))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRL : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (375 / 512)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (375 / 512)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRL : Exterior false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-25000000 / 319601) true))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (-25000000 / 319601) true))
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
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRL : Exterior false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-25000000 / 319601) true)))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false)))
          (Tree.witness (-25000000 / 319601) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-25000000 / 319601) true))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-25000000 / 319601) true)))))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRR : Exterior false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRR : Exterior false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 1 = (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 1 = (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 0 = (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 0 = (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (375 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (375 / 512), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRLTree : Tree :=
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
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRL : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRLTree : Tree :=
  (Tree.split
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false)))))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false))))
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
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (2169851 / 800000) false))))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRL : Exterior false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRRTree : Tree :=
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
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false)))))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRR : Exterior false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRR : Exterior false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-403 / 512), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 = (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-403 / 512), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRR : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 0 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 0 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRRTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRRR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR_checked : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR
private def cover3RLLRLRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (48 / 17) false)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (-1) true)))

private theorem cover3RLLRLRLRRRLLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRRLLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRLLLLRLTree : Tree :=
  (Tree.witness (-1) true)

private theorem cover3RLLRLRLRRRLLLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 cover3RLLRLRLRRRLLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 95) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRRLLLLRRLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRRLLLLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 187) true)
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
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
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
                          (Tree.witness (7 / 48) false))
                        (Tree.witness (-258869541 / 100000000) false))))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-192 / 181) true))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (-64 / 63) true)))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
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
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (-48 / 47) true))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRRLLLLRRLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRRLLLLRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLLLLRRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRLLLLRRLLL) (hr.symm ▸ cover3RLLRLRLRRRLLLLRRLLR)

private def cover3RLLRLRLRRRLLLLRRLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRLLLLRRLR : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLLLLRRL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRLLLLRRLL) (hr.symm ▸ cover3RLLRLRLRRRLLLLRRLR)

private def cover3RLLRLRLRRRLLLLRRRTree : Tree :=
  (Tree.witness (-192 / 191) true)

private theorem cover3RLLRLRLRRRLLLLRRR : Exterior false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLLLLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRLLLLRRL) (hr.symm ▸ cover3RLLRLRLRRRLLLLRRR)


private theorem cover3RLLRLRLRRRLLLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRLLLLRL) (hr.symm ▸ cover3RLLRLRLRRRLLLLRR)


private theorem cover3RLLRLRLRRRLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRLLLLL) (hr.symm ▸ cover3RLLRLRLRRRLLLLR)

private def cover3RLLRLRLRRRLLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRLLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRLLLL) (hr.symm ▸ cover3RLLRLRLRRRLLLR)

private def cover3RLLRLRLRRRLLRTree : Tree :=
  (Tree.witness (-1) true)

private theorem cover3RLLRLRLRRRLLR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRLLL) (hr.symm ▸ cover3RLLRLRLRRRLLR)

private def cover3RLLRLRLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-64 / 63) true)))
    (Tree.witness (192 / 73) false))

private theorem cover3RLLRLRLRRRLRLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 3 cover3RLLRLRLRRRLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRLRLLRLLLLTree : Tree :=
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
    (Tree.witness (8 / 3) false))

private theorem cover3RLLRLRLRRRLRLLRLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 cover3RLLRLRLRRRLRLLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRLRLLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRRRLRLLRLLLRLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 cover3RLLRLRLRRRLRLLRLLLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRLRLLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) false)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false))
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
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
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
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRRLRLLRLLLRLLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 cover3RLLRLRLRRRLRLLRLLLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRLLLRLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLLLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLLLR)

private def cover3RLLRLRLRRRLRLLRLLLRLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRLRLLRLLLRLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 cover3RLLRLRLRRRLRLLRLLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRLLLRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLLR)

private def cover3RLLRLRLRRRLRLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-192 / 73) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRRRLRLLRLLLRLR : Exterior false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRRLRLLRLLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRLLLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLLRLR)

private def cover3RLLRLRLRRRLRLLRLLLRRTree : Tree :=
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
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (-8 / 3) false)
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRRLRLLRLLLRR : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) 0 cover3RLLRLRLRRRLRLLRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRLLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLLRL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLLRR)


private theorem cover3RLLRLRLRRRLRLLRLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLLR)

private def cover3RLLRLRLRRRLRLLRLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRLRLLRLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover3RLLRLRLRRRLRLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLLR)

private def cover3RLLRLRLRRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-48 / 47) true))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.witness (-192 / 185) true))

private theorem cover3RLLRLRLRRRLRLLRLR : Exterior false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRRLRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRLRLLRLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRLR)

private def cover3RLLRLRLRRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (8 / 3) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.witness (8 / 3) false))
        (Tree.witness (-8 / 3) false)))
    (Tree.witness (8 / 3) false))

private theorem cover3RLLRLRLRRRLRLLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover3RLLRLRLRRRLRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRLRLLRL) (hr.symm ▸ cover3RLLRLRLRRRLRLLRR)


private theorem cover3RLLRLRLRRRLRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRLRLLL) (hr.symm ▸ cover3RLLRLRLRRRLRLLR)

private def cover3RLLRLRLRRRLRLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRLRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 cover3RLLRLRLRRRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRLRLL) (hr.symm ▸ cover3RLLRLRLRRRLRLR)

private def cover3RLLRLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (-24 / 23) true)
        (Tree.witness (2169851 / 800000) false)))
    (Tree.witness (-1) true))

private theorem cover3RLLRLRLRRRLRR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover3RLLRLRLRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRLR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRLRL) (hr.symm ▸ cover3RLLRLRLRRRLRR)


private theorem cover3RLLRLRLRRRL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRLL) (hr.symm ▸ cover3RLLRLRLRRRLR)

private def cover3RLLRLRLRRRRLTree : Tree :=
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.split
                            (Tree.witness (-258869541 / 100000000) false)
                            (Tree.witness (7642543 / 50000000) false)))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-258869541 / 100000000) false))))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (-192 / 185) true)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.witness (-32 / 31) true))

private theorem cover3RLLRLRLRRRRL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLLLLLLLLLLLTree : Tree :=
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
                  (Tree.witness (-96 / 37) false)
                  (Tree.split
                    (Tree.witness (-96 / 37) false)
                    (Tree.split
                      (Tree.witness (8 / 3) false)
                      (Tree.witness (-258869541 / 100000000) false))))
                (Tree.split
                  (Tree.witness (-192 / 73) false)
                  (Tree.split
                    (Tree.witness (-192 / 73) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (8 / 3) false))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-258869541 / 100000000) false)))))
              (Tree.witness (-258869541 / 100000000) false))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-192 / 73) false)
            (Tree.split
              (Tree.witness (7 / 48) false)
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
                  (Tree.witness (192 / 71) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (-96 / 37) false))
                    (Tree.witness (7 / 48) false))))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-192 / 73) false))))
        (Tree.witness (9 / 64) false))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRRRRRLLLLLLLLLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (25 / 32)⟩ : Box) 0 cover3RLLRLRLRRRRRLLLLLLLLLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLLLLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) false)
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (8 / 3) false)))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 71) false)
                    (Tree.witness (-258869541 / 100000000) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-258869541 / 100000000) false))
                  (Tree.split
                    (Tree.witness (8 / 3) false)
                    (Tree.witness (-96 / 37) false)))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (-258869541 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-192 / 73) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-258869541 / 100000000) false)))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (-192 / 73) false)))))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRRRRRLLLLLLLLLLLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLLLLLLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLLLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 71) false)
            (Tree.witness (-192 / 73) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-192 / 73) false)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (9 / 64) false))
                (Tree.witness (192 / 71) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-21 / 64) true)))
            (Tree.witness (-192 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) false)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-96 / 37) false))
                  (Tree.witness (13 / 96) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 3) false)
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) false)
                  (Tree.split
                    (Tree.witness (192 / 71) false)
                    (Tree.witness (-96 / 37) false)))
                (Tree.witness (8 / 3) false))))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (-192 / 73) false))

private theorem cover3RLLRLRLRRRRRLLLLLLLLLLLRR : Exterior false false (⟨(17 / 64), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLLLLLLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLLLLLLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLLRL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLLRR)


private theorem cover3RLLRLRLRRRRRLLLLLLLLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (25 / 32), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (192 / 71) false))
                  (Tree.witness (13 / 96) false)))))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-8 / 3) false))))

private theorem cover3RLLRLRLRRRRRLLLLLLLLLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-23 / 32), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-23 / 32), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 3 cover3RLLRLRLRRRRRLLLLLLLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLLLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-23 / 32), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-23 / 32), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLLLLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRRRLLLLLLLLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 2 cover3RLLRLRLRRRRRLLLLLLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLLLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-7 / 32), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-7 / 32), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-192 / 73) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-24 / 23) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) false)
                  (Tree.split
                    (Tree.witness (192 / 71) false)
                    (Tree.witness (-258869541 / 100000000) false)))
                (Tree.split
                  (Tree.witness (-8 / 3) false)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (8 / 3) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 73) false)
                      (Tree.witness (13 / 96) false))
                    (Tree.witness (-258869541 / 100000000) false))
                  (Tree.split
                    (Tree.witness (8 / 3) false)
                    (Tree.witness (-192 / 73) false))))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (192 / 71) false))
              (Tree.witness (7642543 / 50000000) false))))))
    (Tree.witness (-192 / 73) false))

private theorem cover3RLLRLRLRRRRRLLLLLLLLR : Exterior false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (8 / 3) false)
                      (Tree.witness (-31901933 / 100000000) true))))
                (Tree.witness (-65 / 192) true)))
            (Tree.witness (-192 / 73) false))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.witness (8 / 3) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.witness (8 / 3) false))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (-192 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (8 / 3) false))
                (Tree.witness (192 / 71) false))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.split
                  (Tree.witness (-8 / 3) false)
                  (Tree.witness (192 / 73) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-96 / 37) false)))
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-192 / 73) false)))))))
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (192 / 73) false))
                (Tree.witness (-11 / 32) true)))))))
    (Tree.witness (-192 / 73) false))

private theorem cover3RLLRLRLRRRRRLLLLLLLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 71) false)
                    (Tree.witness (-192 / 73) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 73) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-192 / 73) false))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-8 / 3) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (8 / 3) false)
                    (Tree.witness (-8 / 3) false))
                  (Tree.witness (8 / 3) false)))))
          (Tree.witness (8 / 3) false))
        (Tree.witness (192 / 71) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-8 / 3) false)
        (Tree.witness (192 / 73) false))
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.split
          (Tree.witness (-8 / 3) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-192 / 73) false))))))

private theorem cover3RLLRLRLRRRRRLLLLLLLRR : Exterior false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLRL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLRR)


private theorem cover3RLLRLRLRRRRRLLLLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (25 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-8 / 3) false))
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
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (13 / 96) false)))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (1 / 8) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (8 / 3) false))
                    (Tree.witness (8 / 3) false))
                  (Tree.witness (-31901933 / 100000000) true)))
              (Tree.witness (192 / 73) false)))
          (Tree.witness (25 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-8 / 3) false)
                      (Tree.witness (25 / 192) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-192 / 73) false))
                      (Tree.witness (1 / 8) false))
                    (Tree.witness (96 / 37) false)))
                (Tree.witness (-192 / 73) false))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-192 / 73) false))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-8 / 3) false))))))))

private theorem cover3RLLRLRLRRRRRLLLLLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 cover3RLLRLRLRRRRRLLLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLLR)

private def cover3RLLRLRLRRRRRLLLLLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRRRRLLLLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 cover3RLLRLRLRRRRRLLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-3 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 16), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLLR)

private def cover3RLLRLRLRRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-192 / 185) true))
          (Tree.witness (-192 / 185) true))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (2169851 / 800000) false))))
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
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-96 / 91) true))
                  (Tree.witness (23 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (8 / 3) false)
                    (Tree.witness (-192 / 71) false))
                  (Tree.witness (8 / 3) false)))
              (Tree.witness (23 / 192) false)))
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-192 / 179) true)))))
    (Tree.witness (-192 / 179) true))

private theorem cover3RLLRLRLRRRRRLLLLR : Exterior false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRLLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLLR)

private def cover3RLLRLRLRRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.witness (8 / 3) false))
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.split
                  (Tree.witness (-8 / 3) false)
                  (Tree.witness (192 / 73) false)))))
          (Tree.witness (192 / 73) false))
        (Tree.witness (192 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-192 / 73) false))))
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 73) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-67 / 192) true)
                          (Tree.witness (192 / 73) false))
                        (Tree.witness (-11 / 32) true)))
                    (Tree.witness (-192 / 73) false))
                  (Tree.split
                    (Tree.witness (8 / 3) false)
                    (Tree.witness (-8 / 3) false)))
                (Tree.witness (96 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-8 / 3) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 37) false)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (-192 / 71) false)))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-64 / 23) false)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (96 / 37) false))
                (Tree.witness (-35 / 96) true))
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.witness (48 / 19) false))))
    (Tree.witness (-96 / 35) false))

private theorem cover3RLLRLRLRRRRRLLLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 71) false)
            (Tree.split
              (Tree.witness (8 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 73) false)
                    (Tree.split
                      (Tree.witness (96 / 37) false)
                      (Tree.split
                        (Tree.witness (11 / 96) false)
                        (Tree.witness (96 / 37) false))))
                  (Tree.witness (192 / 73) false))
                (Tree.witness (192 / 73) false))))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (8 / 3) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 71) false)
          (Tree.witness (-192 / 179) true))
        (Tree.witness (192 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 35) false)
          (Tree.witness (-64 / 59) true))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 25) false)
            (Tree.witness (-8 / 3) false))
          (Tree.witness (64 / 25) false)))))

private theorem cover3RLLRLRLRRRRRLLLRR : Exterior false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 1 cover3RLLRLRLRRRRRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRLLLRL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLRR)


private theorem cover3RLLRLRLRRRRRLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRRRLLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLLR)

private def cover3RLLRLRLRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-96 / 35) false))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.witness (-192 / 175) true)
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRRRRLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 0 cover3RLLRLRLRRRRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 23) false)
        (Tree.split
          (Tree.witness (-48 / 17) false)
          (Tree.witness (-23 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.split
                        (Tree.witness (64 / 25) false)
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (96 / 37) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (11 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-35 / 96) true)))
            (Tree.witness (96 / 37) false)))
        (Tree.witness (7 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) false)
                (Tree.witness (11 / 96) false))
              (Tree.witness (-48 / 43) true))
            (Tree.witness (-192 / 173) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 35) false)
                    (Tree.split
                      (Tree.witness (96 / 37) false)
                      (Tree.witness (-192 / 71) false)))
                  (Tree.witness (192 / 77) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-96 / 35) false)))
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.witness (-64 / 23) false)))))
              (Tree.witness (-192 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (64 / 25) false)))
              (Tree.witness (-96 / 85) true))))
        (Tree.split
          (Tree.witness (19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (-96 / 35) false))
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (-48 / 17) false)))))))

private theorem cover3RLLRLRLRRRRRLLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) 0 cover3RLLRLRLRRRRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRRRLLRL) (hr.symm ▸ cover3RLLRLRLRRRRRLLRR)


private theorem cover3RLLRLRLRRRRRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRRRRRLLR)

private def cover3RLLRLRLRRRRRLRTree : Tree :=
  (Tree.witness (-192 / 71) false)

private theorem cover3RLLRLRLRRRRRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover3RLLRLRLRRRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRRRRLL) (hr.symm ▸ cover3RLLRLRLRRRRRLR)

private def cover3RLLRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 179) true)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-32 / 29) true)))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.witness (17 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 73) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-64 / 57) true)
              (Tree.witness (3 / 32) false)))
          (Tree.witness (-96 / 85) true))))
    (Tree.witness (-96 / 91) true))

private theorem cover3RLLRLRLRRRRRR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover3RLLRLRLRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRRRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRRRRL) (hr.symm ▸ cover3RLLRLRLRRRRRR)


private theorem cover3RLLRLRLRRRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRRRL) (hr.symm ▸ cover3RLLRLRLRRRRR)


private theorem cover3RLLRLRLRRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRRRR)

public theorem cover3RLLRLRLRRR_checked : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRRR

end CFM.Five.PhaseCover
