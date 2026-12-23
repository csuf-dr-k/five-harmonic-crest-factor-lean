module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1RLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 19) false)
        (Tree.split
          (Tree.witness (96 / 19) false)
          (Tree.split
            (Tree.witness (-6) true)
            (Tree.witness (64 / 13) false))))
      (Tree.witness (96 / 17) false))
    (Tree.witness (192 / 41) false))

private theorem cover1RLRRLLLLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLLLLLLLTree (by decide +kernel)

private def cover1RLRRLLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 7) true)
        (Tree.split
          (Tree.witness (64 / 13) false)
          (Tree.split
            (Tree.witness (192 / 37) false)
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (96 / 19) false)))))
      (Tree.witness (192 / 41) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (13 / 48) false)))
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.witness (-48 / 7) true)
            (Tree.witness (23 / 96) false)))
        (Tree.witness (49 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 25) true)
                    (Tree.witness (17 / 64) false))
                  (Tree.witness (-192 / 25) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) false)
                    (Tree.witness (1 / 4) false))
                  (Tree.split
                    (Tree.witness (192 / 43) false)
                    (Tree.witness (1 / 4) false))))
              (Tree.witness (64 / 15) false)))
          (Tree.split
            (Tree.witness (-8) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) false)
                    (Tree.witness (1 / 4) false))
                  (Tree.witness (-192 / 25) true)))
              (Tree.witness (4) false))))
        (Tree.witness (48 / 11) false))))

private theorem cover1RLRRLLLLLLRLLL : Exterior true false (⟨(0), (1 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover1RLRRLLLLLLRLLLTree (by decide +kernel)

private def cover1RLRRLLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-6) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 5) true)
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (24 / 5) false)))
          (Tree.witness (-32 / 5) true)))
      (Tree.split
        (Tree.witness (-192 / 29) true)
        (Tree.witness (192 / 41) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 9) true)
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-64 / 9) true))
            (Tree.witness (41 / 192) false))))
      (Tree.split
        (Tree.witness (-192 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) false)
                  (Tree.split
                    (Tree.witness (-96 / 13) true)
                    (Tree.witness (15 / 64) false)))
                (Tree.witness (47 / 192) false))
              (Tree.witness (192 / 43) false)))
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.witness (96 / 23) false))
              (Tree.witness (64 / 15) false)))))))

private theorem cover1RLRRLLLLLLRLLR : Exterior true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover1RLRRLLLLLLRLLRTree (by decide +kernel)


private theorem cover1RLRRLLLLLLRLL : Exterior true false (⟨(0), (1 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1), (-7 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-7 / 8), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLLLLLLRLLL) (hr.symm ▸ cover1RLRRLLLLLLRLLR)

private def cover1RLRRLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (16 / 3) false)
      (Tree.split
        (Tree.witness (15 / 64) false)
        (Tree.witness (64 / 13) false)))
    (Tree.split
      (Tree.witness (24 / 5) false)
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.witness (32 / 7) false))))

private theorem cover1RLRRLLLLLLRLR : Exterior true false (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover1RLRRLLLLLLRLRTree (by decide +kernel)


private theorem cover1RLRRLLLLLLRL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLLLLLLRLL) (hr.symm ▸ cover1RLRRLLLLLLRLR)

private def cover1RLRRLLLLLLRRTree : Tree :=
  (Tree.witness (4) false)

private theorem cover1RLRRLLLLLLRR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover1RLRRLLLLLLRRTree (by decide +kernel)


private theorem cover1RLRRLLLLLLR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLLLLLRL) (hr.symm ▸ cover1RLRRLLLLLLRR)


private theorem cover1RLRRLLLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLLLLLLL) (hr.symm ▸ cover1RLRRLLLLLLR)

private def cover1RLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 3) true)
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.witness (192 / 37) false)))
          (Tree.witness (-32 / 5) true))
        (Tree.witness (-192 / 31) true))
      (Tree.split
        (Tree.witness (64 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.witness (16 / 3) false))
            (Tree.witness (64 / 13) false))
          (Tree.split
            (Tree.witness (-32 / 5) true)
            (Tree.witness (192 / 43) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 7) true)
              (Tree.split
                (Tree.witness (24 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 5) true)
                      (Tree.witness (24 / 5) false))
                    (Tree.witness (-79 / 192) true))
                  (Tree.witness (-96 / 13) true))))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.witness (4) false))))
      (Tree.witness (192 / 43) false)))

private theorem cover1RLRRLLLLLRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLLLLLRLTree (by decide +kernel)

private def cover1RLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.witness (41 / 192) false))
                (Tree.witness (-48 / 7) true)))
            (Tree.witness (-8) true)))
        (Tree.witness (-64 / 9) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (24 / 5) false)))
                (Tree.witness (-192 / 29) true))
              (Tree.witness (24 / 5) false))
            (Tree.witness (192 / 41) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.split
                      (Tree.witness (-48 / 7) true)
                      (Tree.witness (-43 / 48) true)))
                  (Tree.witness (-169 / 192) true)))
              (Tree.witness (-43 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) false)
                (Tree.split
                  (Tree.witness (48 / 11) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.witness (43 / 192) false))
                    (Tree.witness (64 / 15) false))))
              (Tree.witness (32 / 7) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 32) true)
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (192 / 43) false)))
          (Tree.split
            (Tree.witness (-43 / 48) true)
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.split
                (Tree.witness (96 / 23) false)
                (Tree.witness (-85 / 96) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) false)
          (Tree.split
            (Tree.witness (-192 / 19) true)
            (Tree.witness (192 / 49) false)))
        (Tree.witness (-64 / 7) true))
      (Tree.witness (96 / 25) false)))

private theorem cover1RLRRLLLLLRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLLLLLRRTree (by decide +kernel)


private theorem cover1RLRRLLLLLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLLLLLRL) (hr.symm ▸ cover1RLRRLLLLLRR)


private theorem cover1RLRRLLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLLLLLL) (hr.symm ▸ cover1RLRRLLLLLR)

private def cover1RLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) false)
    (Tree.split
      (Tree.witness (64 / 13) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.witness (192 / 43) false)
              (Tree.witness (-29 / 32) true)))
          (Tree.witness (64 / 13) false))
        (Tree.witness (192 / 43) false))))

private theorem cover1RLRRLLLLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover1RLRRLLLLRTree (by decide +kernel)


private theorem cover1RLRRLLLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLLLLL) (hr.symm ▸ cover1RLRRLLLLR)

private def cover1RLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) false)
          (Tree.witness (-25 / 64) true))
        (Tree.witness (64 / 17) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) false)
              (Tree.witness (-73 / 192) true))
            (Tree.witness (192 / 47) false))
          (Tree.witness (-15 / 32) true))
        (Tree.witness (32 / 9) false)))
    (Tree.witness (4) false))

private theorem cover1RLRRLLLR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover1RLRRLLLRTree (by decide +kernel)


private theorem cover1RLRRLLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLLL) (hr.symm ▸ cover1RLRRLLLR)

private def cover1RLRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.split
                    (Tree.witness (-5 / 24) true)
                    (Tree.split
                      (Tree.witness (192 / 47) false)
                      (Tree.split
                        (Tree.witness (64 / 15) false)
                        (Tree.witness (25 / 96) false)))))
                (Tree.witness (-41 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-8) true)
                        (Tree.witness (-11 / 48) true))
                      (Tree.witness (-8) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 23) false)
                        (Tree.witness (25 / 96) false))
                      (Tree.split
                        (Tree.witness (96 / 23) false)
                        (Tree.witness (25 / 96) false)))))
                (Tree.witness (1 / 4) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (48 / 11) false))
                (Tree.witness (11 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (96 / 23) false))
                (Tree.witness (11 / 48) false)))))
        (Tree.witness (11 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 25) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 23) true)
                        (Tree.witness (13 / 48) false))
                      (Tree.witness (-8) true))))
                (Tree.witness (49 / 192) false))
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-96 / 11) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (4) false))
                (Tree.witness (43 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 23) true)
                        (Tree.witness (47 / 192) false))
                      (Tree.witness (-192 / 23) true))
                    (Tree.witness (96 / 23) false)))
                (Tree.witness (43 / 192) false)))))
        (Tree.witness (7 / 32) false)))
    (Tree.witness (47 / 192) false))

private theorem cover1RLRRLLRLLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover1RLRRLLRLLLLLTree (by decide +kernel)

private def cover1RLRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) false)
                (Tree.witness (-47 / 192) true))
              (Tree.split
                (Tree.witness (192 / 49) false)
                (Tree.witness (-15 / 64) true)))
            (Tree.witness (192 / 47) false))
          (Tree.witness (4) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.witness (-15 / 64) true))
                (Tree.witness (-1 / 4) true))))
          (Tree.witness (-49 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8) true)
                    (Tree.witness (192 / 47) false))
                  (Tree.witness (4) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.split
                      (Tree.witness (-43 / 192) true)
                      (Tree.split
                        (Tree.witness (-48 / 5) true)
                        (Tree.witness (-23 / 96) true))))
                  (Tree.witness (-23 / 96) true)))
              (Tree.witness (-192 / 19) true))
            (Tree.split
              (Tree.witness (192 / 49) false)
              (Tree.split
                (Tree.witness (192 / 47) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 25) false)
                      (Tree.split
                        (Tree.witness (-48 / 5) true)
                        (Tree.split
                          (Tree.witness (43 / 192) false)
                          (Tree.witness (192 / 49) false))))
                    (Tree.witness (4) false))
                  (Tree.witness (4) false)))))
          (Tree.witness (96 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (96 / 25) false))
                (Tree.witness (-47 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (48 / 13) false))
                (Tree.witness (1 / 4) false))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (192 / 53) false)))))
    (Tree.split
      (Tree.witness (64 / 17) false)
      (Tree.split
        (Tree.witness (64 / 15) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) false)
                (Tree.witness (7 / 32) false))
              (Tree.split
                (Tree.witness (192 / 49) false)
                (Tree.witness (41 / 192) false)))
            (Tree.witness (192 / 47) false))
          (Tree.witness (192 / 49) false)))))

private theorem cover1RLRRLLRLLLLR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover1RLRRLLRLLLLRTree (by decide +kernel)


private theorem cover1RLRRLLRLLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLRLLLLL) (hr.symm ▸ cover1RLRRLLRLLLLR)

private def cover1RLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (19 / 96) false)
    (Tree.split
      (Tree.witness (-49 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.witness (192 / 53) false))
          (Tree.witness (-47 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 192) false)
            (Tree.witness (24 / 7) false))
          (Tree.witness (5 / 24) false)))))

private theorem cover1RLRRLLRLLLR : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1), (-3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLLRLLLRTree (by decide +kernel)


private theorem cover1RLRRLLRLLL : Exterior true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLLRLLLL) (hr.symm ▸ cover1RLRRLLRLLLR)

private def cover1RLRRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 192) false)
          (Tree.split
            (Tree.witness (-8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.split
                    (Tree.witness (-8) true)
                    (Tree.split
                      (Tree.witness (4) false)
                      (Tree.witness (-192 / 23) true))))
                (Tree.witness (43 / 192) false))
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (15 / 64) false)))))
        (Tree.witness (43 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 7) true)
            (Tree.witness (13 / 64) false))
          (Tree.witness (-192 / 23) true))
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.witness (13 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (96 / 23) false))
                (Tree.witness (19 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) false)
                      (Tree.witness (-96 / 11) true))
                    (Tree.witness (96 / 23) false)))
                (Tree.witness (19 / 96) false)))
            (Tree.witness (5 / 24) false)))
        (Tree.witness (35 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-179 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.split
                    (Tree.witness (-192 / 23) true)
                    (Tree.split
                      (Tree.witness (4) false)
                      (Tree.witness (-96 / 11) true))))
                (Tree.witness (19 / 96) false))
              (Tree.split
                (Tree.witness (-192 / 23) true)
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 23) true)
                    (Tree.witness (-59 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 96) true)
                  (Tree.witness (96 / 23) false))
                (Tree.witness (-29 / 32) true))
              (Tree.witness (-15 / 16) true))))
        (Tree.witness (17 / 96) false))))

private theorem cover1RLRRLLRLLRLL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover1RLRRLLRLLRLLTree (by decide +kernel)

private def cover1RLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (96 / 25) false))
                (Tree.witness (96 / 25) false)))
            (Tree.witness (-192 / 19) true)))
        (Tree.witness (192 / 55) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.witness (-49 / 192) true))
            (Tree.witness (-48 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 9) false)
                    (Tree.witness (-32 / 3) true))
                  (Tree.witness (64 / 17) false)))
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (11 / 48) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (7 / 32) false))
                (Tree.split
                  (Tree.witness (-48 / 5) true)
                  (Tree.split
                    (Tree.witness (48 / 13) false)
                    (Tree.witness (-32 / 3) true))))
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.split
                  (Tree.witness (-32 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 64) false)
                        (Tree.witness (48 / 13) false))
                      (Tree.witness (13 / 64) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 64) false)
                        (Tree.witness (-192 / 17) true))
                      (Tree.witness (5 / 24) false))))))))
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.witness (192 / 55) false)
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (32 / 9) false))
                (Tree.witness (32 / 9) false)))))))
    (Tree.split
      (Tree.witness (-192 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-192 / 17) true)))
            (Tree.witness (-48 / 5) true)))
        (Tree.witness (-64 / 5) true))))

private theorem cover1RLRRLLRLLRLRL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLLRLLRLRLTree (by decide +kernel)

private def cover1RLRRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 25) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 13) false)
              (Tree.witness (5 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (64 / 17) false))
              (Tree.witness (41 / 192) false)))
          (Tree.witness (48 / 13) false))
        (Tree.witness (48 / 13) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 5) true)
                  (Tree.witness (96 / 25) false))
                (Tree.witness (96 / 25) false)))
            (Tree.witness (-192 / 19) true))
          (Tree.witness (64 / 17) false))
        (Tree.witness (64 / 17) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (192 / 55) false))
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (37 / 192) false)
                        (Tree.witness (-192 / 17) true))
                      (Tree.witness (37 / 192) false)))
                  (Tree.witness (19 / 96) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 5) true)
                  (Tree.witness (13 / 64) false))
                (Tree.split
                  (Tree.witness (-192 / 19) true)
                  (Tree.split
                    (Tree.witness (48 / 13) false)
                    (Tree.witness (-32 / 3) true))))
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.witness (-12) true))
                      (Tree.witness (3 / 16) false)))))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) false)
              (Tree.witness (35 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (64 / 17) false))
              (Tree.witness (37 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 9) false)
            (Tree.split
              (Tree.witness (32 / 9) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-12) true)
                  (Tree.witness (192 / 55) false))
                (Tree.witness (192 / 55) false))))
          (Tree.witness (48 / 13) false)))))

private theorem cover1RLRRLLRLLRLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLLRLLRLRRTree (by decide +kernel)


private theorem cover1RLRRLLRLLRLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLLRLLRLRL) (hr.symm ▸ cover1RLRRLLRLLRLRR)


private theorem cover1RLRRLLRLLRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLRLLRLL) (hr.symm ▸ cover1RLRRLLRLLRLR)

private def cover1RLRRLLRLLRRLTree : Tree :=
  (Tree.witness (3 / 16) false)

private theorem cover1RLRRLLRLLRRL : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover1RLRRLLRLLRRLTree (by decide +kernel)

private def cover1RLRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 96) true)
          (Tree.witness (13 / 64) false))
        (Tree.witness (-25 / 96) true))
      (Tree.witness (-17 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 19) true)
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.witness (3 / 16) false))))
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 5) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.witness (-12) true)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (96 / 29) false)))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-64 / 5) true))))
      (Tree.split
        (Tree.witness (37 / 192) false)
        (Tree.witness (-13 / 48) true))))

private theorem cover1RLRRLLRLLRRRL : Exterior true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLLRLLRRRLTree (by decide +kernel)

private def cover1RLRRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.witness (192 / 55) false)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (24 / 7) false))))
          (Tree.witness (192 / 53) false)))
      (Tree.witness (19 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 9) false)
                      (Tree.witness (13 / 64) false))
                    (Tree.split
                      (Tree.witness (64 / 19) false)
                      (Tree.witness (5 / 24) false)))
                  (Tree.witness (192 / 55) false))
                (Tree.witness (192 / 55) false))
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (192 / 59) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 5) true)
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.split
                          (Tree.witness (-12) true)
                          (Tree.witness (13 / 64) false))))
                    (Tree.witness (-12) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 55) false)
                      (Tree.witness (37 / 192) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (192 / 55) false))
                      (Tree.witness (19 / 96) false))))
                (Tree.witness (96 / 29) false))
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 29) false)
                      (Tree.split
                        (Tree.witness (19 / 96) false)
                        (Tree.witness (-53 / 192) true)))
                    (Tree.witness (-16) true))
                  (Tree.witness (192 / 59) false)))))
          (Tree.split
            (Tree.witness (192 / 55) false)
            (Tree.split
              (Tree.witness (192 / 55) false)
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (192 / 55) false))))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.witness (-53 / 192) true))
                      (Tree.witness (-9 / 32) true)))
                  (Tree.witness (3 / 16) false)))
              (Tree.witness (11 / 64) false)))
          (Tree.witness (11 / 64) false)))))

private theorem cover1RLRRLLRLLRRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLLRLLRRRRTree (by decide +kernel)


private theorem cover1RLRRLLRLLRRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLLRLLRRRL) (hr.symm ▸ cover1RLRRLLRLLRRRR)


private theorem cover1RLRRLLRLLRR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLRLLRRL) (hr.symm ▸ cover1RLRRLLRLLRRR)


private theorem cover1RLRRLLRLLR : Exterior true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLLRLLRL) (hr.symm ▸ cover1RLRRLLRLLRR)


private theorem cover1RLRRLLRLL : Exterior true false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLLRLLL) (hr.symm ▸ cover1RLRRLLRLLR)

private def cover1RLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.witness (48 / 11) false))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) false)
              (Tree.witness (37 / 192) false))
            (Tree.split
              (Tree.witness (4) false)
              (Tree.witness (17 / 96) false)))
          (Tree.witness (64 / 15) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 192) false)
            (Tree.witness (-185 / 192) true))
          (Tree.witness (-1) true))
        (Tree.witness (48 / 13) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (192 / 49) false))
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (192 / 53) false))
              (Tree.witness (5 / 32) false)))
          (Tree.witness (192 / 53) false)))))

private theorem cover1RLRRLLRLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1RLRRLLRLRTree (by decide +kernel)


private theorem cover1RLRRLLRL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLLRLL) (hr.symm ▸ cover1RLRRLLRLR)

private def cover1RLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (64 / 19) false))
          (Tree.witness (192 / 61) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 7) false)
              (Tree.split
                (Tree.witness (192 / 55) false)
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (64 / 19) false))))
            (Tree.witness (192 / 53) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-192 / 13) true)))
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-59 / 192) true)))
            (Tree.split
              (Tree.witness (192 / 61) false)
              (Tree.split
                (Tree.witness (96 / 29) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.witness (96 / 29) false))
                          (Tree.witness (192 / 59) false))
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (192 / 59) false))
                  (Tree.witness (192 / 59) false)))))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (192 / 55) false))

private theorem cover1RLRRLLRR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover1RLRRLLRRTree (by decide +kernel)


private theorem cover1RLRRLLR : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLLRL) (hr.symm ▸ cover1RLRRLLRR)


private theorem cover1RLRRLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLLL) (hr.symm ▸ cover1RLRRLLR)

public theorem cover1RLRRLL_checked : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := cover1RLRRLL
private def cover3LRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (48 / 35) false))
            (Tree.witness (96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-85 / 96) true)
                      (Tree.witness (48 / 35) false))
                    (Tree.witness (-11 / 12) true)))
                (Tree.split
                  (Tree.witness (-64 / 5) true)
                  (Tree.split
                    (Tree.witness (-32 / 3) true)
                    (Tree.witness (-185 / 192) true))))
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (192 / 137) false))
                    (Tree.witness (96 / 71) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-16) true)
                          (Tree.split
                            (Tree.witness (-192 / 11) true)
                            (Tree.witness (64 / 47) false)))
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.split
                        (Tree.witness (16 / 11) false)
                        (Tree.witness (-25000000 / 319601) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-179 / 192) true)
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.witness (96 / 71) false))))))
            (Tree.split
              (Tree.witness (-91 / 96) true)
              (Tree.witness (48 / 37) false)))))
      (Tree.witness (192 / 137) false))
    (Tree.witness (48 / 41) false))

private theorem cover3LRLLL : Exterior false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover3LRLLLTree (by decide +kernel)

private def cover3LRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-157 / 192) true)
        (Tree.witness (64 / 43) false))
      (Tree.witness (-155 / 192) true))
    (Tree.witness (-5 / 6) true))

private theorem cover3LRLLRLLL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LRLLRLLLTree (by decide +kernel)

private def cover3LRLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 48) true)
    (Tree.witness (-64 / 35) false))

private theorem cover3LRLLRLLRLLL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) 3 cover3LRLLRLLRLLLTree (by decide +kernel)

private def cover3LRLLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (-173 / 192) true)))
        (Tree.witness (96 / 65) false))
      (Tree.witness (64 / 45) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 32) true)
        (Tree.split
          (Tree.witness (17 / 64) false)
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.witness (-175 / 192) true))))
      (Tree.witness (-89 / 96) true)))

private theorem cover3LRLLRLLRLLRL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover3LRLLRLLRLLRLTree (by decide +kernel)

private def cover3LRLLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 35) false)
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (-48 / 25) false)))
              (Tree.witness (-179 / 192) true))
            (Tree.witness (-32 / 17) false))
          (Tree.witness (-192 / 101) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 101) false)
                        (Tree.witness (64 / 47) false))
                      (Tree.witness (-96 / 49) false))
                    (Tree.witness (-64 / 33) false)))
                (Tree.witness (96 / 71) false))
              (Tree.witness (4 / 3) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (192 / 149) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 33) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.witness (192 / 145) false))
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.witness (-192 / 95) false)))
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.split
                (Tree.witness (-192 / 101) false)
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.witness (-192 / 97) false)))))))
      (Tree.split
        (Tree.witness (-31 / 32) true)
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.witness (-187 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (41 / 192) false)
                      (Tree.witness (4 / 3) false))
                    (Tree.witness (7 / 32) false))))
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-179 / 192) true))
          (Tree.witness (-192 / 95) false)))
      (Tree.witness (-47 / 48) true)))

private theorem cover3LRLLRLLRLLRR : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) 0 cover3LRLLRLLRLLRRTree (by decide +kernel)


private theorem cover3LRLLRLLRLLR : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRLLRLLRL) (hr.symm ▸ cover3LRLLRLLRLLRR)


private theorem cover3LRLLRLLRLL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRLLRLLL) (hr.symm ▸ cover3LRLLRLLRLLR)

private def cover3LRLLRLLRLRTree : Tree :=
  (Tree.witness (-15 / 16) true)

private theorem cover3LRLLRLLRLR : Exterior false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LRLLRLLRLRTree (by decide +kernel)


private theorem cover3LRLLRLLRL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRLLRLL) (hr.symm ▸ cover3LRLLRLLRLR)

private def cover3LRLLRLLRRTree : Tree :=
  (Tree.witness (-59 / 64) true)

private theorem cover3LRLLRLLRR : Exterior false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover3LRLLRLLRRTree (by decide +kernel)


private theorem cover3LRLLRLLR : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRLLRL) (hr.symm ▸ cover3LRLLRLLRR)


private theorem cover3LRLLRLL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRLLL) (hr.symm ▸ cover3LRLLRLLR)

private def cover3LRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 61) false)
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 48) false)
          (Tree.witness (96 / 61) false))
        (Tree.witness (64 / 45) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.split
                      (Tree.witness (64 / 49) false)
                      (Tree.split
                        (Tree.witness (-35 / 192) true)
                        (Tree.witness (32 / 25) false))))
                  (Tree.witness (192 / 139) false))
                (Tree.witness (192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4 / 3) false)
                      (Tree.witness (41 / 192) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 149) false)
                            (Tree.witness (-64 / 31) false))
                          (Tree.witness (192 / 151) false)))
                      (Tree.split
                        (Tree.witness (19 / 96) false)
                        (Tree.split
                          (Tree.witness (-96 / 47) false)
                          (Tree.split
                            (Tree.witness (19 / 96) false)
                            (Tree.split
                              (Tree.witness (-11 / 64) true)
                              (Tree.witness (37 / 192) false)))))))
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.split
                      (Tree.witness (-37 / 192) true)
                      (Tree.witness (3 / 16) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.split
                      (Tree.witness (16 / 13) false)
                      (Tree.witness (-47 / 48) true)))
                  (Tree.witness (192 / 145) false)))))
          (Tree.witness (96 / 71) false))
        (Tree.witness (96 / 77) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.split
                  (Tree.witness (-95 / 96) true)
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (-95 / 96) true))
                      (Tree.witness (-95 / 96) true)))))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-1) true))))
          (Tree.witness (13 / 64) false))
        (Tree.split
          (Tree.witness (-179 / 192) true)
          (Tree.witness (192 / 163) false)))))

private theorem cover3LRLLRLR : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 cover3LRLLRLRTree (by decide +kernel)


private theorem cover3LRLLRL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRLL) (hr.symm ▸ cover3LRLLRLR)

private def cover3LRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 8) true)
          (Tree.split
            (Tree.witness (-23 / 24) true)
            (Tree.witness (192 / 149) false)))
        (Tree.witness (-185 / 192) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.witness (4 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-23 / 24) true))
              (Tree.witness (-31 / 32) true))
            (Tree.witness (192 / 137) false))))
      (Tree.split
        (Tree.witness (64 / 53) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (16 / 13) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (192 / 161) false))))))

private theorem cover3LRLLRR : Exterior false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover3LRLLRRTree (by decide +kernel)


private theorem cover3LRLLR : Exterior false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRL) (hr.symm ▸ cover3LRLLRR)


private theorem cover3LRLL : Exterior false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LRLLL) (hr.symm ▸ cover3LRLLR)

private def cover3LRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (-1) true)))
                (Tree.witness (-25000000 / 319601) true)))))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (48 / 35) false)))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.witness (191 / 192) false)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (96 / 67) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (91 / 96) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (11 / 12) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (96 / 79) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (-5 / 24) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 49) false)
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.witness (192 / 151) false))))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (192 / 157) false))
                  (Tree.witness (-47 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (191 / 192) false)
                (Tree.witness (192) true))
              (Tree.witness (23 / 24) false))))
        (Tree.witness (192 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 61) true)
        (Tree.witness (-192) true))
      (Tree.split
        (Tree.witness (173 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.witness (48) true)))
            (Tree.witness (5 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.witness (192 / 7) true)))
            (Tree.witness (77 / 96) false))))))

private theorem cover3LRLRL : Exterior false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover3LRLRLTree (by decide +kernel)

private def cover3LRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (-192 / 95) false))
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-24 / 11) false))
      (Tree.witness (-192 / 91) false))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3LRLRRLL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 cover3LRLRRLLTree (by decide +kernel)

private def cover3LRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 96) true)
              (Tree.witness (-25000000 / 319601) true))
            (Tree.witness (-7 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 31) false)
                    (Tree.witness (64 / 53) false))
                  (Tree.witness (64 / 55) false)))
              (Tree.witness (-25000000 / 319601) true))
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.witness (-19 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 95) false)
                    (Tree.witness (-5 / 24) true)))
                (Tree.split
                  (Tree.witness (-5 / 24) true)
                  (Tree.witness (-192 / 91) false)))
              (Tree.witness (-96) true))
            (Tree.witness (-43 / 192) true))
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 53) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (6 / 5) false)
                      (Tree.witness (-41 / 192) true))
                    (Tree.witness (-7 / 32) true))
                  (Tree.split
                    (Tree.witness (-64 / 29) false)
                    (Tree.witness (24 / 19) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.witness (-24 / 11) false)
                    (Tree.witness (-11 / 48) true)))
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.witness (-192 / 85) false)))))))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (-25000000 / 319601) true))))))
    (Tree.witness (-41 / 192) true))

private theorem cover3LRLRRLRLLL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LRLRRLRLLLTree (by decide +kernel)

private def cover3LRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.witness (-64 / 29) false))
            (Tree.witness (1) false))
          (Tree.witness (23 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (16 / 13) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (1) false))
                  (Tree.witness (95 / 96) false))
                (Tree.witness (-96 / 43) false))))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.witness (-258869541 / 100000000) false))))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.witness (1) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 32) true)
              (Tree.witness (96) true))
            (Tree.witness (-25 / 96) true))
          (Tree.witness (11 / 12) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.witness (-49 / 192) true))
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 64) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (-47 / 192) true))))))

private theorem cover3LRLRRLRLLR : Exterior false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LRLRRLRLLRTree (by decide +kernel)


private theorem cover3LRLRRLRLL : Exterior false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LRLRRLRLLL) (hr.symm ▸ cover3LRLRRLRLLR)

private def cover3LRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (-47 / 192) true)))
          (Tree.split
            (Tree.witness (-64 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 89) false)
                    (Tree.witness (-13 / 64) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-96 / 43) false))))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-96 / 43) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (-53 / 192) true))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 161) false)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-15 / 64) true))
            (Tree.witness (-15 / 64) true)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (-19 / 64) true))))))

private theorem cover3LRLRRLRLRL : Exterior false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LRLRRLRLRLTree (by decide +kernel)

private def cover3LRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 27) false)
                    (Tree.witness (-47 / 192) true))
                  (Tree.witness (192 / 163) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (-11 / 48) true))
                  (Tree.witness (-192 / 191) true))))
            (Tree.witness (1) false))
          (Tree.witness (48 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (64 / 55) false))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-32 / 31) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (-13 / 48) true))
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (23 / 24) false)
              (Tree.witness (-49 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.witness (-9 / 32) true)))
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (-25 / 96) true))
                  (Tree.witness (47 / 48) false))
                (Tree.witness (-48 / 47) true))
              (Tree.witness (-258869541 / 100000000) false)))))))

private theorem cover3LRLRRLRLRR : Exterior false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LRLRRLRLRRTree (by decide +kernel)


private theorem cover3LRLRRLRLR : Exterior false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LRLRRLRLRL) (hr.symm ▸ cover3LRLRRLRLRR)


private theorem cover3LRLRRLRL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LRLRRLRLL) (hr.symm ▸ cover3LRLRRLRLR)

private def cover3LRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.witness (-64 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (23 / 24) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) false)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (-9 / 32) true))))
          (Tree.witness (192 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
          (Tree.witness (-48 / 17) false))
        (Tree.witness (-5 / 16) true))
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-8 / 3) false))
            (Tree.witness (-192 / 73) false))
          (Tree.witness (-192 / 67) false)))))

private theorem cover3LRLRRLRR : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover3LRLRRLRRTree (by decide +kernel)


private theorem cover3LRLRRLR : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLRRLRL) (hr.symm ▸ cover3LRLRRLRR)


private theorem cover3LRLRRL : Exterior false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLRRLL) (hr.symm ▸ cover3LRLRRLR)

private def cover3LRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 11) true)
            (Tree.witness (175 / 192) false))
          (Tree.witness (173 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (91 / 96) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (11 / 12) false))
                  (Tree.witness (-12 / 11) true))
                (Tree.witness (-96 / 91) true))))
          (Tree.witness (-192 / 181) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 7) true)
                    (Tree.witness (161 / 192) false))
                  (Tree.witness (155 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (83 / 96) false)
                      (Tree.witness (-48 / 17) false)))
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (157 / 192) false))))
              (Tree.witness (32 / 3) true)))
          (Tree.split
            (Tree.witness (-96 / 83) true)
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.split
                (Tree.witness (73 / 96) false)
                (Tree.witness (-192 / 65) false)))))
        (Tree.witness (-48 / 17) false))))

private theorem cover3LRLRRR : Exterior false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover3LRLRRRTree (by decide +kernel)


private theorem cover3LRLRR : Exterior false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLRRL) (hr.symm ▸ cover3LRLRRR)


private theorem cover3LRLR : Exterior false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLRL) (hr.symm ▸ cover3LRLRR)


private theorem cover3LRL : Exterior false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLL) (hr.symm ▸ cover3LRLR)

private def cover3LRRLTree : Tree :=
  (Tree.witness (16 / 13) false)

private theorem cover3LRRL : Exterior false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover3LRRLTree (by decide +kernel)

private def cover3LRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (187 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (192) true))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (181 / 192) false))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (85 / 96) false)
                (Tree.split
                  (Tree.witness (187 / 192) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (169 / 192) false))))
              (Tree.witness (-59 / 192) true)))))
      (Tree.witness (27 / 32) false))
    (Tree.witness (27 / 32) false))

private theorem cover3LRRRL : Exterior false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover3LRRRLTree (by decide +kernel)

private def cover3LRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.witness (175 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 24) false)
                        (Tree.witness (-7 / 24) true))
                      (Tree.witness (-55 / 192) true)))))
              (Tree.witness (29 / 32) false))))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.witness (59 / 64) false)
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (89 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 64) false)
                (Tree.split
                  (Tree.witness (53 / 64) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (155 / 192) false))))
              (Tree.witness (-5 / 16) true))
            (Tree.witness (49 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 17) false)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.split
                      (Tree.witness (-64 / 53) true)
                      (Tree.witness (-59 / 192) true))))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-96 / 31) false))))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 48) false)
                (Tree.split
                  (Tree.witness (79 / 96) false)
                  (Tree.witness (-192 / 61) false)))
              (Tree.witness (-59 / 192) true)))))
      (Tree.witness (157 / 192) false)))

private theorem cover3LRRRR : Exterior false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover3LRRRRTree (by decide +kernel)


private theorem cover3LRRR : Exterior false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRRRL) (hr.symm ▸ cover3LRRRR)


private theorem cover3LRR : Exterior false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRRL) (hr.symm ▸ cover3LRRR)


private theorem cover3LR : Exterior false false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRL) (hr.symm ▸ cover3LRR)

public theorem cover3LR_checked : Exterior false false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3LR
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLL : Exterior false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-258869541 / 100000000) false)
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true))))
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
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
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-25000000 / 319601) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRLTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRL : Exterior false false (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-258869541 / 100000000) false)
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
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
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-258869541 / 100000000) false)))))
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))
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
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false))))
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
                        (Tree.witness (-258869541 / 100000000) false)))))
                (Tree.witness (-258869541 / 100000000) false))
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
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLL : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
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
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRL : Exterior false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLLTree : Tree :=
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
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLL : Exterior false false (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.split
                            (Tree.witness (-258869541 / 100000000) false)
                            (Tree.witness (2169851 / 800000) false)))
                        (Tree.witness (-25000000 / 319601) true))
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLL : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (-25000000 / 319601) true)))
                        (Tree.witness (-25000000 / 319601) true)))))
                (Tree.witness (-25000000 / 319601) true)))))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLL : Exterior false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false)))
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
                            (Tree.split
                              (Tree.witness (-25000000 / 319601) true)
                              (Tree.witness (7642543 / 50000000) false))
                            (Tree.witness (2169851 / 800000) false))
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (-25000000 / 319601) true)
                              (Tree.witness (7642543 / 50000000) false))))
                        (Tree.witness (-25000000 / 319601) true)))
                    (Tree.witness (-25000000 / 319601) true))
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
                            (Tree.witness (2169851 / 800000) false)))
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (-25000000 / 319601) true)))))))
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-25000000 / 319601) true)))
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-25000000 / 319601) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    Tree.localLeaf)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false)))
            Tree.localLeaf))
        (Tree.witness (-25000000 / 319601) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLR : Exterior false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLL : Exterior false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLRTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLR : Exterior false false (⟨(63 / 256), (127 / 512), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLL : Exterior false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))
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
                    (Tree.witness (-25000000 / 319601) true))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (2169851 / 800000) false)))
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
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (2169851 / 800000) false))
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
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (7642543 / 50000000) false))))))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false)))))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLL : Exterior false false (⟨(127 / 512), (255 / 1024), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (255 / 1024), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-258869541 / 100000000) false))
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
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLR : Exterior false false (⟨(255 / 1024), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(255 / 1024), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLL : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 = (⟨(127 / 512), (255 / 1024), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 = (⟨(255 / 1024), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLRTree : Tree :=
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
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLR : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLL : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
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
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (2169851 / 800000) false))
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
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (7642543 / 50000000) false))))))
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
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (7642543 / 50000000) false))
            Tree.localLeaf))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            Tree.localLeaf))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            Tree.localLeaf)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLR : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRL : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRR : Exterior false false (⟨(127 / 512), (1 / 4), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLR : Exterior false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-135 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-135 / 512), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRL : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 = (⟨(63 / 256), (127 / 512), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 = (⟨(127 / 512), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                Tree.localLeaf)
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-25000000 / 319601) true)))
      (Tree.witness (-25000000 / 319601) true))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                Tree.localLeaf)
              (Tree.split
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (2169851 / 800000) false))
                Tree.localLeaf))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRL : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-67 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-67 / 256), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRRTree : Tree :=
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
      (Tree.witness (-25000000 / 319601) true)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRRTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRRR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRR_checked : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRR
private def cover3RLLRLRLRRLRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLRL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRRLRRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover3RLLRLRLRRLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRRLRRLRLLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 cover3RLLRLRLRRLRRLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLRRLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.witness (7642543 / 50000000) false)))
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-31901933 / 100000000) true)
                            (Tree.split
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
                                  (Tree.witness (2169851 / 800000) false)))
                              (Tree.split
                                (Tree.witness (7642543 / 50000000) false)
                                (Tree.witness (-31901933 / 100000000) true))))
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.split
                              (Tree.witness (8 / 3) false)
                              (Tree.witness (7642543 / 50000000) false))))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (2169851 / 800000) false)
                            (Tree.split
                              (Tree.witness (2169851 / 800000) false)
                              (Tree.witness (-31901933 / 100000000) true)))
                          (Tree.witness (2169851 / 800000) false)))
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-31901933 / 100000000) true))))))
              (Tree.witness (-31901933 / 100000000) true)))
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
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (8 / 3) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-31901933 / 100000000) true))))

private theorem cover3RLLRLRLRRLRRLRLLLRLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRLRRLRLLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLRRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLRRLRLLLRLLR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRLRRLRLLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLRLLLRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLRRLRLLLRLLL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLLLRLLR)

private def cover3RLLRLRLRRLRRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (192 / 71) false)
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLRRLRLLLRLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) 0 cover3RLLRLRLRRLRRLRLLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLRLLLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLRRLRLLLRLL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLLLRLR)

private def cover3RLLRLRLRRLRRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRRLRRLRLLLRR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 cover3RLLRLRLRRLRRLRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLRLLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLRRLRLLLRL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLLLRR)


private theorem cover3RLLRLRLRRLRRLRLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLRRLRLLLL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLLLR)

private def cover3RLLRLRLRRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (25 / 192) false)))

private theorem cover3RLLRLRLRRLRRLRLLR : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRLRRLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLRRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLLR)

private def cover3RLLRLRLRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLRRLRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 cover3RLLRLRLRRLRRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLRRLRLL) (hr.symm ▸ cover3RLLRLRLRRLRRLRLR)

private def cover3RLLRLRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.witness (-65 / 192) true))

private theorem cover3RLLRLRLRRLRRLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 cover3RLLRLRLRRLRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLRRLRL) (hr.symm ▸ cover3RLLRLRLRRLRRLRR)


private theorem cover3RLLRLRLRRLRRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLRRLL) (hr.symm ▸ cover3RLLRLRLRRLRRLR)

private def cover3RLLRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (23 / 192) false)))

private theorem cover3RLLRLRLRRLRRR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover3RLLRLRLRRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLRRL) (hr.symm ▸ cover3RLLRLRLRRLRRR)


private theorem cover3RLLRLRLRRLR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLRL) (hr.symm ▸ cover3RLLRLRLRRLRR)

public theorem cover3RLLRLRLRRLR_checked : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRRLR

end CFM.Five.PhaseCover
