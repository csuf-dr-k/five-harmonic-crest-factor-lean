module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1RLRRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-51 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 5) true)
                  (Tree.split
                    (Tree.witness (-192 / 29) true)
                    (Tree.witness (64 / 13) false)))
                (Tree.witness (-192 / 29) true))
              (Tree.witness (-133 / 192) true))
            (Tree.split
              (Tree.witness (96 / 19) false)
              (Tree.witness (-49 / 64) true))))
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.witness (-192 / 29) true)
            (Tree.split
              (Tree.witness (32 / 7) false)
              (Tree.witness (-163 / 192) true)))))
      (Tree.witness (-25 / 32) true)))

private theorem cover1RLRRLRLLLLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) 0 cover1RLRRLRLLLLLLTree (by decide +kernel)

private def cover1RLRRLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 7) true)
                (Tree.witness (-43 / 96) true))
              (Tree.witness (-64 / 9) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.witness (-31 / 64) true))
              (Tree.witness (-64 / 9) true))))
        (Tree.witness (-27 / 64) true))
      (Tree.witness (-96 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.witness (-109 / 192) true))
              (Tree.witness (-96 / 13) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-8) true))))
        (Tree.witness (-15 / 32) true))
      (Tree.witness (-96 / 11) true)))

private theorem cover1RLRRLRLLLLLRL : Exterior true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover1RLRRLRLLLLLRLTree (by decide +kernel)

private def cover1RLRRLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 13) true)
                      (Tree.witness (-9 / 16) true))
                    (Tree.witness (-96 / 13) true))
                  (Tree.witness (-113 / 192) true))
                (Tree.split
                  (Tree.witness (32 / 7) false)
                  (Tree.witness (-133 / 192) true)))
              (Tree.witness (-47 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.split
                  (Tree.witness (32 / 7) false)
                  (Tree.witness (-23 / 32) true)))
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (48 / 11) false)))))
        (Tree.witness (32 / 7) false))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) false)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (64 / 15) false))
              (Tree.witness (-101 / 192) true))))
        (Tree.witness (48 / 11) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.witness (-8) true))
        (Tree.witness (48 / 11) false))
      (Tree.witness (192 / 47) false)))

private theorem cover1RLRRLRLLLLLRRL : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover1RLRRLRLLLLLRRLTree (by decide +kernel)

private def cover1RLRRLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (-192 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.split
                        (Tree.witness (-8) true)
                        (Tree.witness (-45 / 64) true))))
                  (Tree.witness (-71 / 96) true)))))
          (Tree.witness (-139 / 192) true))
        (Tree.witness (-67 / 96) true))
      (Tree.split
        (Tree.witness (-97 / 192) true)
        (Tree.witness (-29 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 11) true)
        (Tree.witness (-145 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 23) true)
                (Tree.split
                  (Tree.witness (192 / 47) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 11) true)
                      (Tree.witness (-33 / 64) true))
                    (Tree.witness (-96 / 11) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (-96 / 11) true))
                  (Tree.witness (-48 / 5) true))
                (Tree.split
                  (Tree.witness (192 / 47) false)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (96 / 25) false)))))
            (Tree.witness (-48 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 11) true)
                (Tree.witness (-47 / 64) true))
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.witness (-29 / 48) true)))
                  (Tree.witness (-23 / 32) true))))
            (Tree.witness (-48 / 5) true)))
        (Tree.split
          (Tree.witness (192 / 47) false)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) false)
                  (Tree.witness (-149 / 192) true))
                (Tree.witness (96 / 25) false))))))))

private theorem cover1RLRRLRLLLLLRRR : Exterior true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 cover1RLRRLRLLLLLRRRTree (by decide +kernel)


private theorem cover1RLRRLRLLLLLRR : Exterior true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRLLLLLRRL) (hr.symm ▸ cover1RLRRLRLLLLLRRR)


private theorem cover1RLRRLRLLLLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRLLLLLRL) (hr.symm ▸ cover1RLRRLRLLLLLRR)


private theorem cover1RLRRLRLLLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRLLLLLL) (hr.symm ▸ cover1RLRRLRLLLLLR)

private def cover1RLRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 25) true)
          (Tree.witness (-55 / 64) true))
        (Tree.witness (-29 / 32) true)))
    (Tree.split
      (Tree.witness (-192 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.witness (4) false))
            (Tree.witness (96 / 25) false))
          (Tree.split
            (Tree.witness (-192 / 19) true)
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.witness (192 / 49) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.split
              (Tree.witness (-64 / 7) true)
              (Tree.split
                (Tree.witness (96 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.split
                      (Tree.witness (-192 / 19) true)
                      (Tree.witness (96 / 25) false)))
                  (Tree.witness (-192 / 19) true)))))
          (Tree.witness (-192 / 19) true)))))

private theorem cover1RLRRLRLLLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover1RLRRLRLLLLRTree (by decide +kernel)


private theorem cover1RLRRLRLLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRLLLLL) (hr.symm ▸ cover1RLRRLRLLLLR)

private def cover1RLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-32 / 3) true))
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.witness (-32 / 3) true))
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-19 / 24) true))))
          (Tree.witness (-51 / 64) true))))
    (Tree.split
      (Tree.witness (-43 / 48) true)
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-83 / 96) true)))
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-59 / 64) true)))))

private theorem cover1RLRRLRLLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover1RLRRLRLLLRTree (by decide +kernel)


private theorem cover1RLRRLRLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRLLLL) (hr.symm ▸ cover1RLRRLRLLLR)

private def cover1RLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.witness (192 / 47) false))))
          (Tree.witness (32 / 7) false)))
      (Tree.split
        (Tree.witness (-175 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (4) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (96 / 25) false))
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (192 / 55) false))))
          (Tree.witness (192 / 47) false))))
    (Tree.witness (-37 / 48) true))

private theorem cover1RLRRLRLLR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover1RLRRLRLLRTree (by decide +kernel)


private theorem cover1RLRRLRLL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRLLL) (hr.symm ▸ cover1RLRRLRLLR)

private def cover1RLRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-48 / 5) true))
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (-48 / 5) true))))
            (Tree.witness (-25 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.witness (96 / 25) false))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.witness (192 / 49) false))
                    (Tree.witness (-49 / 96) true)))
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 24) true)
                          (Tree.witness (-192 / 19) true))
                        (Tree.split
                          (Tree.witness (-121 / 192) true)
                          (Tree.witness (-32 / 3) true))))
                    (Tree.witness (-13 / 24) true))))
              (Tree.split
                (Tree.witness (4) false)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 25) false)
                        (Tree.split
                          (Tree.witness (-43 / 64) true)
                          (Tree.witness (32 / 9) false)))
                      (Tree.witness (96 / 25) false))
                    (Tree.witness (-107 / 192) true)))))
            (Tree.witness (-35 / 64) true)))))
    (Tree.witness (-101 / 192) true))

private theorem cover1RLRRLRLRLLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 3 cover1RLRRLRLRLLLTree (by decide +kernel)

private def cover1RLRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.witness (-13 / 32) true))
          (Tree.witness (-192 / 17) true))
        (Tree.witness (-192 / 17) true))
      (Tree.split
        (Tree.witness (48 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 53) false)
                (Tree.witness (-192 / 17) true))
              (Tree.witness (192 / 53) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 53) false)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (-96 / 7) true)))
              (Tree.witness (192 / 53) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.witness (24 / 7) false))
            (Tree.witness (192 / 59) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.witness (-192 / 11) true)))
      (Tree.split
        (Tree.witness (32 / 9) false)
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.witness (96 / 29) false)))))

private theorem cover1RLRRLRLRLLR : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover1RLRRLRLRLLRTree (by decide +kernel)


private theorem cover1RLRRLRLRLL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRLRLLL) (hr.symm ▸ cover1RLRRLRLRLLR)

private def cover1RLRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-192 / 19) true))
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-192 / 17) true))))
            (Tree.witness (-9 / 16) true)))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.witness (-71 / 96) true))
            (Tree.witness (-61 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 19) true)
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-29 / 48) true)))
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (-139 / 192) true)))
    (Tree.witness (-115 / 192) true))

private theorem cover1RLRRLRLRLRL : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 3 cover1RLRRLRLRLRLTree (by decide +kernel)

private def cover1RLRRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 5) true)
                    (Tree.witness (-79 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 64) true)
                        (Tree.witness (-64 / 5) true))
                      (Tree.split
                        (Tree.witness (-145 / 192) true)
                        (Tree.witness (-96 / 7) true)))
                    (Tree.split
                      (Tree.witness (48 / 13) false)
                      (Tree.witness (-77 / 96) true))))
                (Tree.split
                  (Tree.witness (-64 / 5) true)
                  (Tree.split
                    (Tree.witness (-12) true)
                    (Tree.split
                      (Tree.witness (192 / 53) false)
                      (Tree.witness (-53 / 64) true)))))
              (Tree.witness (-157 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (-96 / 7) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-96 / 7) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.witness (192 / 55) false))
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.witness (192 / 55) false))))
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16) true)
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-35 / 64) true))))))
        (Tree.split
          (Tree.witness (-96 / 7) true)
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (96 / 29) false))
                (Tree.witness (-192 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.split
                    (Tree.witness (-192 / 13) true)
                    (Tree.split
                      (Tree.witness (192 / 59) false)
                      (Tree.witness (-157 / 192) true))))
                (Tree.witness (-16) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-16) true))
              (Tree.witness (-157 / 192) true))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.split
            (Tree.witness (-16) true)
            (Tree.witness (-27 / 32) true))))))

private theorem cover1RLRRLRLRLRRL : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover1RLRRLRLRLRRLTree (by decide +kernel)

private def cover1RLRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (-113 / 192) true))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-107 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-16) true)
            (Tree.split
              (Tree.witness (96 / 29) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 11) true)
                    (Tree.split
                      (Tree.witness (96 / 29) false)
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.split
                          (Tree.witness (-96 / 5) true)
                          (Tree.witness (-109 / 192) true)))))
                  (Tree.witness (-55 / 96) true))
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.split
                    (Tree.witness (-192 / 11) true)
                    (Tree.witness (192 / 61) false))))))
          (Tree.witness (-33 / 64) true)))
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.witness (-79 / 96) true))
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-192 / 7) true))
              (Tree.witness (-161 / 192) true)))
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.witness (-9 / 16) true))))))

private theorem cover1RLRRLRLRLRRR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) 0 cover1RLRRLRLRLRRRTree (by decide +kernel)


private theorem cover1RLRRLRLRLRR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRLRLRRL) (hr.symm ▸ cover1RLRRLRLRLRRR)


private theorem cover1RLRRLRLRLR : Exterior true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRLRLRL) (hr.symm ▸ cover1RLRRLRLRLRR)


private theorem cover1RLRRLRLRL : Exterior true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLRLRLL) (hr.symm ▸ cover1RLRRLRLRLR)

private def cover1RLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) false)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (96 / 25) false)))
          (Tree.witness (64 / 15) false))
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.witness (96 / 25) false)))
      (Tree.witness (32 / 9) false))
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-149 / 192) true)
                      (Tree.witness (32 / 9) false))
                    (Tree.witness (-7 / 8) true))
                  (Tree.witness (-163 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 9) false)
                    (Tree.witness (-49 / 64) true))
                  (Tree.witness (32 / 9) false)))
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 55) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-57 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (24 / 7) false)
                            (Tree.witness (-167 / 192) true))
                          (Tree.witness (-163 / 192) true)))
                      (Tree.split
                        (Tree.witness (-59 / 64) true)
                        (Tree.witness (16 / 5) false))))
                  (Tree.witness (192 / 55) false))))
            (Tree.witness (-41 / 48) true))
          (Tree.split
            (Tree.witness (192 / 53) false)
            (Tree.witness (-179 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (192 / 59) false))
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-77 / 96) true)
                      (Tree.split
                        (Tree.witness (-57 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (96 / 31) false)
                            (Tree.witness (-85 / 96) true))
                          (Tree.witness (-83 / 96) true))))
                    (Tree.witness (-29 / 32) true))
                  (Tree.witness (-7 / 8) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-55 / 96) true)
                          (Tree.witness (64 / 21) false))
                        (Tree.witness (-125 / 192) true)))
                    (Tree.witness (-5 / 6) true))
                  (Tree.witness (-143 / 192) true)))))
          (Tree.split
            (Tree.witness (192 / 55) false)
            (Tree.witness (-13 / 16) true))))))

private theorem cover1RLRRLRLRR : Exterior true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover1RLRRLRLRRTree (by decide +kernel)


private theorem cover1RLRRLRLR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRRLRLRL) (hr.symm ▸ cover1RLRRLRLRR)


private theorem cover1RLRRLRL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRRLRLL) (hr.symm ▸ cover1RLRRLRLR)

public theorem cover1RLRRLRL_checked : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := cover1RLRRLRL
private def cover2RRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 5) true)
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 35) false)
                  (Tree.split
                    (Tree.witness (48) true)
                    (Tree.split
                      (Tree.witness (64 / 25) false)
                      (Tree.witness (-192 / 67) false))))
                (Tree.split
                  (Tree.witness (-192 / 71) false)
                  (Tree.split
                    (Tree.witness (-32 / 11) false)
                    (Tree.split
                      (Tree.witness (192 / 77) false)
                      (Tree.witness (-64 / 23) false)))))
              (Tree.witness (-192 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8 / 3) false)
                      (Tree.witness (-8 / 3) false))
                    (Tree.witness (96 / 37) false))
                  (Tree.witness (48 / 19) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.witness (192 / 77) false))
                  (Tree.witness (32 / 13) false)))
              (Tree.witness (-32 / 11) false))))
        (Tree.split
          (Tree.witness (-96 / 35) false)
          (Tree.split
            (Tree.witness (-32 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 11) false)
                  (Tree.witness (96 / 41) false))
                (Tree.witness (-16 / 5) false))
              (Tree.witness (-48 / 17) false)))))
      (Tree.witness (-192 / 71) false)))

private theorem cover2RRLLLLLL : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLLLLLLTree (by decide +kernel)

private def cover2RRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16) true)
        (Tree.witness (-5 / 8) true))
      (Tree.split
        (Tree.witness (64 / 3) true)
        (Tree.split
          (Tree.witness (16) true)
          (Tree.witness (-9 / 16) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 65) false)
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.witness (-19 / 24) true))))))
      (Tree.witness (192 / 19) true)))

private theorem cover2RRLLLLLRL : Exterior false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLLLLRLTree (by decide +kernel)

private def cover2RRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 83) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 65) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-3) false))
                  (Tree.witness (-48 / 17) false)))
              (Tree.witness (-45 / 64) true))
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-16 / 5) false))))))
        (Tree.split
          (Tree.witness (192 / 79) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 5) false)
                  (Tree.witness (-192 / 65) false))
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.witness (-185 / 192) true)))
              (Tree.witness (-3 / 4) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.witness (192 / 85) false))
              (Tree.witness (96 / 43) false)))))
      (Tree.witness (-11 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 43) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.witness (64 / 29) false))
              (Tree.witness (96 / 43) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 67) false)
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.split
                  (Tree.witness (192 / 85) false)
                  (Tree.witness (-64 / 21) false))))
            (Tree.witness (-192 / 61) false)))
        (Tree.split
          (Tree.witness (192 / 83) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 21) false)
              (Tree.witness (24 / 11) false))
            (Tree.witness (-192 / 55) false))))
      (Tree.witness (48 / 23) false)))

private theorem cover2RRLLLLLRRL : Exterior false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLLLLLRRLTree (by decide +kernel)

private def cover2RRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 61) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 12) true)
            (Tree.witness (-16 / 5) false))
          (Tree.witness (-1) true)))
      (Tree.witness (-145 / 192) true))
    (Tree.split
      (Tree.witness (-64 / 21) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.witness (-37 / 48) true))
            (Tree.split
              (Tree.witness (-16 / 5) false)
              (Tree.witness (-131 / 192) true)))
          (Tree.witness (-192 / 53) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) false)
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (-64 / 19) false)))
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.witness (-139 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 5) false)
              (Tree.witness (-85 / 96) true))
            (Tree.witness (-32 / 9) false))))))

private theorem cover2RRLLLLLRRR : Exterior false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLLLLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLRR : Exterior false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLRRL) (hr.symm ▸ cover2RRLLLLLRRR)


private theorem cover2RRLLLLLR : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLRL) (hr.symm ▸ cover2RRLLLLLRR)


private theorem cover2RRLLLLL : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLL) (hr.symm ▸ cover2RRLLLLLR)

private def cover2RRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-32 / 11) false)))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-192 / 61) false)))))
        (Tree.witness (-192 / 65) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (-3) false))
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (-96 / 77) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (-16 / 5) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 9) false)
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (-96 / 29) false)))))
        (Tree.witness (-96 / 31) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 5) true)
          (Tree.witness (-89 / 192) true))
        (Tree.witness (64 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 59) false)
                    (Tree.witness (32 / 15) false))
                  (Tree.split
                    (Tree.witness (-64 / 19) false)
                    (Tree.witness (-49 / 96) true)))
                (Tree.witness (-16 / 5) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.split
                    (Tree.witness (-192 / 53) false)
                    (Tree.witness (48 / 23) false)))
                (Tree.witness (-64 / 19) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.split
                  (Tree.witness (2) false)
                  (Tree.witness (8) true)))
              (Tree.witness (192 / 97) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-32 / 9) false))
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-48 / 13) false)))
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 25) false)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-13 / 24) true))))))
        (Tree.witness (-4) false))))

private theorem cover2RRLLLLR : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 cover2RRLLLLRTree (by decide +kernel)


private theorem cover2RRLLLL : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLL) (hr.symm ▸ cover2RRLLLLR)

private def cover2RRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 35) false)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-3) false)
                      (Tree.witness (-83 / 96) true))
                    (Tree.witness (-64 / 19) false))
                  (Tree.witness (-192 / 55) false))))
            (Tree.witness (-96 / 29) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 17) false)
              (Tree.witness (23 / 48) false))
            (Tree.witness (-16 / 5) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-29 / 32) true))
            (Tree.witness (-24 / 7) false))
          (Tree.witness (-192 / 53) false))))
    (Tree.witness (-192 / 55) false))

private theorem cover2RRLLLR : Exterior false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RRLLLRTree (by decide +kernel)


private theorem cover2RRLLL : Exterior false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLL) (hr.symm ▸ cover2RRLLLR)

private def cover2RRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.witness (-1) true))
              (Tree.witness (64 / 25) false)))
          (Tree.split
            (Tree.witness (-96 / 95) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.split
                    (Tree.witness (-64 / 59) true)
                    (Tree.witness (192 / 79) false)))
                (Tree.witness (-64 / 61) true))
              (Tree.witness (-64 / 57) true))))
        (Tree.witness (-1) true))
      (Tree.witness (-192 / 179) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-89 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.witness (-64 / 61) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 23) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-192 / 49) false)))
              (Tree.split
                (Tree.witness (192 / 89) false)
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.witness (96 / 41) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (32 / 15) false))))))

private theorem cover2RRLLRLL : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 cover2RRLLRLLTree (by decide +kernel)

private def cover2RRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (24 / 11) false))
                (Tree.split
                  (Tree.witness (-192 / 163) true)
                  (Tree.split
                    (Tree.witness (-24 / 7) false)
                    (Tree.witness (-24 / 19) true))))
              (Tree.witness (-192 / 167) true))
            (Tree.witness (-6 / 5) true)))
        (Tree.split
          (Tree.witness (-24 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 9) false)
                        (Tree.witness (-43 / 96) true))
                      (Tree.witness (-64 / 19) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) true)
                        (Tree.witness (-79 / 192) true))
                      (Tree.witness (-192 / 155) true))))
                (Tree.witness (1 / 192) false))
              (Tree.witness (-192 / 145) true))
            (Tree.witness (-192 / 143) true))))
      (Tree.witness (-32 / 27) true))
    (Tree.witness (-24 / 19) true))

private theorem cover2RRLLRLRL : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLLRLRLTree (by decide +kernel)

private def cover2RRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.witness (-64 / 17) false))
          (Tree.split
            (Tree.witness (192 / 83) false)
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.split
                (Tree.witness (-32 / 27) true)
                (Tree.witness (24 / 11) false)))))
        (Tree.witness (48 / 23) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-32 / 9) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 43) false)
                      (Tree.witness (-11 / 24) true))
                    (Tree.witness (-48 / 13) false)))
                (Tree.witness (2) false))
              (Tree.witness (-89 / 192) true))
            (Tree.witness (-192 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 11) false)
                    (Tree.witness (-96 / 71) true))
                  (Tree.witness (24 / 11) false))
                (Tree.witness (24 / 11) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (0) false)
                        (Tree.witness (-43 / 96) true))
                      (Tree.witness (-91 / 192) true)))
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (-192 / 143) true)))
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (192 / 95) false))))
            (Tree.witness (-64 / 15) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 101) false)
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.split
                (Tree.witness (-64 / 15) false)
                (Tree.witness (-109 / 192) true))))
          (Tree.witness (24 / 13) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2) false)
              (Tree.witness (-4) false))
            (Tree.witness (-192 / 53) false))
          (Tree.split
            (Tree.witness (96 / 47) false)
            (Tree.witness (-192 / 49) false))))
      (Tree.witness (-64 / 15) false)))

private theorem cover2RRLLRLRRL : Exterior false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLRLRRLTree (by decide +kernel)

private def cover2RRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 29) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.witness (192 / 91) false)))
            (Tree.witness (-192 / 139) true))
          (Tree.split
            (Tree.witness (192 / 89) false)
            (Tree.witness (-64 / 49) true)))
        (Tree.witness (192 / 95) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 85) true)
        (Tree.witness (96 / 49) false))
      (Tree.split
        (Tree.witness (-64 / 51) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.witness (-32 / 7) false))
            (Tree.witness (-192 / 47) false))
          (Tree.split
            (Tree.witness (192 / 97) false)
            (Tree.witness (-4 / 3) true))))))

private theorem cover2RRLLRLRRR : Exterior false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLRLRRRTree (by decide +kernel)


private theorem cover2RRLLRLRR : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLRLRRL) (hr.symm ▸ cover2RRLLRLRRR)


private theorem cover2RRLLRLR : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLRLRL) (hr.symm ▸ cover2RRLLRLRR)


private theorem cover2RRLLRL : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLRLL) (hr.symm ▸ cover2RRLLRLR)

private def cover2RRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.witness (-96 / 23) false))

private theorem cover2RRLLRR : Exterior false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RRLLRRTree (by decide +kernel)


private theorem cover2RRLLR : Exterior false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLRL) (hr.symm ▸ cover2RRLLRR)


private theorem cover2RRLL : Exterior false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLL) (hr.symm ▸ cover2RRLLR)

private def cover2RRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-155 / 192) true))))
        (Tree.witness (-139 / 192) true))
      (Tree.witness (-53 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (-133 / 192) true))
            (Tree.witness (6) true)))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (192 / 29) true)))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.split
                      (Tree.witness (-64 / 17) false)
                      (Tree.witness (-37 / 48) true)))))
              (Tree.witness (-51 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-48 / 11) false)))
              (Tree.witness (-23 / 32) true)))))
      (Tree.witness (-67 / 96) true)))

private theorem cover2RRLRLL : Exterior false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRLRLLTree (by decide +kernel)

private def cover2RRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (48 / 7) true))
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (192 / 31) true))))
            (Tree.witness (-53 / 64) true)))
        (Tree.split
          (Tree.witness (79 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.witness (-4) false))
                (Tree.witness (41 / 96) false)))
            (Tree.witness (71 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (-64 / 15) false)))
              (Tree.witness (-175 / 192) true))
            (Tree.witness (-61 / 64) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-96 / 25) false))
                (Tree.witness (-96 / 23) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))))
    (Tree.witness (-179 / 192) true))

private theorem cover2RRLRLRL : Exterior false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 cover2RRLRLRLTree (by decide +kernel)

private def cover2RRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (192 / 37) true))))
          (Tree.witness (192 / 31) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-4) false)
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.split
                  (Tree.witness (73 / 192) false)
                  (Tree.witness (-96 / 19) false)))))
          (Tree.witness (64 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 43) false)
            (Tree.witness (-77 / 96) true))
          (Tree.split
            (Tree.witness (-192 / 47) false)
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-24 / 5) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (-64 / 13) false))
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (-192 / 43) false)))
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (-192 / 35) false))))
          (Tree.witness (-192 / 43) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.witness (192 / 127) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.witness (-43 / 48) true))
            (Tree.witness (-91 / 96) true))
          (Tree.witness (64 / 15) true)))
      (Tree.split
        (Tree.witness (-13 / 16) true)
        (Tree.split
          (Tree.witness (-63 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.witness (-167 / 192) true)
                  (Tree.witness (-16 / 3) false)))
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-179 / 192) true))))))

private theorem cover2RRLRLRR : Exterior false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 3 cover2RRLRLRRTree (by decide +kernel)


private theorem cover2RRLRLR : Exterior false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLRL) (hr.symm ▸ cover2RRLRLRR)


private theorem cover2RRLRL : Exterior false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLL) (hr.symm ▸ cover2RRLRLR)

private def cover2RRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.witness (-41 / 48) true)))
        (Tree.witness (-15 / 16) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 53) false)
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 53) false)
                    (Tree.witness (-32 / 7) false))
                  (Tree.witness (192 / 109) false))
                (Tree.witness (-71 / 96) true))))
          (Tree.witness (192 / 107) false))
        (Tree.witness (-3 / 4) true)))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 25) false)
                        (Tree.witness (-61 / 64) true))
                      (Tree.witness (-64 / 15) false))
                    (Tree.witness (-96 / 23) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-32 / 7) false))
                    (Tree.witness (-32 / 7) false)))
                (Tree.witness (-59 / 64) true))
              (Tree.split
                (Tree.witness (-48 / 11) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-96 / 19) false))
                  (Tree.witness (96 / 59) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 23) false)
                (Tree.witness (-1) true))
              (Tree.witness (-24 / 5) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 17) false)
                    (Tree.witness (-32 / 31) true))
                  (Tree.witness (192 / 103) false))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-96 / 19) false)
                (Tree.witness (192 / 115) false)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-96 / 17) false))))
        (Tree.witness (-85 / 96) true))))

private theorem cover2RRLRR : Exterior false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover2RRLRRTree (by decide +kernel)


private theorem cover2RRLR : Exterior false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RRLRL) (hr.symm ▸ cover2RRLRR)


private theorem cover2RRL : Exterior false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRLL) (hr.symm ▸ cover2RRLR)

private def cover2RRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (-64 / 19) false))
                (Tree.witness (-13 / 32) true))
              (Tree.witness (-11 / 24) true)))
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 9) false)
                  (Tree.split
                    (Tree.witness (0) false)
                    (Tree.witness (-96 / 79) true)))
                (Tree.witness (-192 / 53) false))
              (Tree.witness (-79 / 192) true))))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 43) false)
              (Tree.witness (-25 / 48) true)))))
      (Tree.witness (-47 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 5) false)
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-192 / 55) false))
                (Tree.witness (-192 / 53) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 59) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-48 / 13) false))
                  (Tree.witness (-1 / 192) false))
                (Tree.witness (-96 / 25) false)))
            (Tree.witness (-48 / 13) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-4) false)
              (Tree.witness (-31 / 64) true))
            (Tree.witness (-64 / 15) false))
          (Tree.witness (-48 / 11) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.split
                      (Tree.witness (-192 / 145) true)
                      (Tree.witness (-5 / 12) true)))
                  (Tree.witness (-1 / 64) false))
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (-7 / 16) true)
                    (Tree.witness (-96 / 67) true))))
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (-23 / 48) true)))))
        (Tree.witness (-91 / 192) true))))

private theorem cover2RRRLL : Exterior false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2RRRLLTree (by decide +kernel)

private def cover2RRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (0) false)
            (Tree.split
              (Tree.split
                (Tree.witness (0) false)
                (Tree.witness (-24 / 19) true))
              (Tree.witness (-192 / 149) true)))
          (Tree.witness (-3 / 64) false)))
      (Tree.witness (-1 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.split
                      (Tree.witness (-95 / 192) true)
                      (Tree.split
                        (Tree.witness (-1 / 2) true)
                        (Tree.witness (-192 / 131) true))))
                  (Tree.witness (-95 / 192) true))))
            (Tree.witness (-33 / 64) true))
          (Tree.witness (-103 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 13) false)
          (Tree.split
            (Tree.witness (-1 / 32) false)
            (Tree.witness (-13 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 43) true)
                  (Tree.witness (-11 / 24) true)))
              (Tree.witness (-1 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 48) true)
                        (Tree.witness (-192 / 41) false))
                      (Tree.witness (192 / 107) false))
                    (Tree.witness (192 / 101) false))
                  (Tree.witness (-103 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 23) false)
                  (Tree.witness (-13 / 24) true))
                (Tree.split
                  (Tree.witness (64 / 33) false)
                  (Tree.witness (-95 / 192) true)))))
          (Tree.witness (-95 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 17) true)
            (Tree.split
              (Tree.witness (-192 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 3) false)
                  (Tree.split
                    (Tree.witness (-96 / 65) true)
                    (Tree.split
                      (Tree.witness (-192 / 35) false)
                      (Tree.split
                        (Tree.witness (192 / 107) false)
                        (Tree.witness (-192 / 125) true)))))
                (Tree.witness (-3 / 2) true))))
          (Tree.split
            (Tree.witness (-1 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-192 / 35) false))
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.witness (-192 / 119) true)
                  (Tree.witness (-103 / 192) true)))))))))

private theorem cover2RRRLRLL : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 3 cover2RRRLRLLTree (by decide +kernel)

private def cover2RRRLRLRTree : Tree :=
  (Tree.witness (-13 / 192) false)

private theorem cover2RRRLRLR : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 3 cover2RRRLRLRTree (by decide +kernel)


private theorem cover2RRRLRL : Exterior false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRRLRLL) (hr.symm ▸ cover2RRRLRLR)

private def cover2RRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 35) true)
      (Tree.split
        (Tree.witness (-192 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 67) true)
            (Tree.split
              (Tree.witness (-192 / 139) true)
              (Tree.witness (-96 / 19) false)))
          (Tree.witness (-64 / 45) true))))
    (Tree.split
      (Tree.witness (-7 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-24 / 5) false)
            (Tree.witness (-23 / 48) true)))
        (Tree.split
          (Tree.witness (-17 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 119) true)
            (Tree.witness (-11 / 96) false))))))

private theorem cover2RRRLRR : Exterior false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover2RRRLRRTree (by decide +kernel)


private theorem cover2RRRLR : Exterior false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRRLRL) (hr.symm ▸ cover2RRRLRR)


private theorem cover2RRRL : Exterior false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRRLL) (hr.symm ▸ cover2RRRLR)

private def cover2RRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.witness (-11 / 16) true))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.witness (-192 / 29) false))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) false)
                  (Tree.witness (-151 / 192) true))
                (Tree.witness (-96 / 11) false)))))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.witness (24 / 7) true)
            (Tree.witness (-71 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 11) false)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (-192 / 37) false)))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.witness (-121 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 39) false)
                      (Tree.witness (-16 / 3) false))
                    (Tree.split
                      (Tree.witness (16 / 9) false)
                      (Tree.witness (-96 / 17) false)))
                  (Tree.witness (32 / 19) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-48 / 7) false)))
                  (Tree.witness (-131 / 192) true)))))
          (Tree.witness (-17 / 24) true))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 9) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.witness (-192 / 23) false))
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-192 / 23) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (-192 / 25) false)))
          (Tree.witness (-137 / 192) true)))))

private theorem cover2RRRR : Exterior false true (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover2RRRRTree (by decide +kernel)


private theorem cover2RRR : Exterior false true (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRRL) (hr.symm ▸ cover2RRRR)


private theorem cover2RR : Exterior false true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRL) (hr.symm ▸ cover2RRR)

public theorem cover2RR_checked : Exterior false true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover2RR
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLLTree : Tree :=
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
                  (Tree.witness (2169851 / 800000) false)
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (5 / 32) false))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true))))
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 35) false)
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-25000000 / 319601) true)))
                    (Tree.witness (-64) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-64) true))))))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (7642543 / 50000000) false))))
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
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRLR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL_checked : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL
private def cover3RLLRLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLRL : Exterior false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover3RLLRLRLRLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 cover3RLLRLRLRLLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRLTree : Tree :=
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
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLRRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 3 cover3RLLRLRLRLLLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLRRRRLL : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRLLLRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLRRRRLRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover3RLLRLRLRLLLRRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRLTree : Tree :=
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
    (Tree.witness (8 / 3) false))

private theorem cover3RLLRLRLRLLLRRRRLRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 cover3RLLRLRLRLLLRRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLRRRRLRRRLL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRLLLRRRRLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 cover3RLLRLRLRLLLRRRRLRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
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
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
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
            (Tree.witness (-25000000 / 319601) true)))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 cover3RLLRLRLRLLLRRRRLRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLRRRRLRRRLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (-31901933 / 100000000) true))))
      (Tree.witness (-31901933 / 100000000) true))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLRRRRLRRRLRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLL : Exterior false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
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
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false)))
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false))))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-31901933 / 100000000) true))))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-258869541 / 100000000) false)
                            (Tree.witness (2169851 / 800000) false))
                          (Tree.witness (-31901933 / 100000000) true))
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false)))))
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-258869541 / 100000000) false)))))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (-31 / 96) true)))))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRLR)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLLR)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLRTree : Tree :=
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

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRLR)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-25000000 / 319601) true))))
          (Tree.witness (-31901933 / 100000000) true)))))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLRRRRLRRRLRRRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRLR)

private def cover3RLLRLRLRLLLRRRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (-21 / 64) true))))

private theorem cover3RLLRLRLRLLLRRRRLRRRLRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) 0 cover3RLLRLRLRLLLRRRRLRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRLRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLRR)


private theorem cover3RLLRLRLRLLLRRRRLRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRLR)

private def cover3RLLRLRLRLLLRRRRLRRRRTree : Tree :=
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

private theorem cover3RLLRLRLRLLLRRRRLRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) 0 cover3RLLRLRLRLLLRRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRRLRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRRR)


private theorem cover3RLLRLRLRLLLRRRRLRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRRR)


private theorem cover3RLLRLRLRLLLRRRRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLRR)


private theorem cover3RLLRLRLRLLLRRRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRLR)

private def cover3RLLRLRLRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 96) true)
    (Tree.witness (8 / 3) false))

private theorem cover3RLLRLRLRLLLRRRRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover3RLLRLRLRLLLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLRRRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRRR)


private theorem cover3RLLRLRLRLLLRRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRRR)


private theorem cover3RLLRLRLRLLLRR : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLRRR)


private theorem cover3RLLRLRLRLLLR : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLRL) (hr.symm ▸ cover3RLLRLRLRLLLRR)

public theorem cover3RLLRLRLRLLLR_checked : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover3RLLRLRLRLLLR
private def cover3RLLRLRLRRLLLLRRRLRRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRRLRRL_checked : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRL
private def cover3RLLRLRLRRLLLLRRRLRRRLLTree : Tree :=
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
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))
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
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLLTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRRLRRRLL_checked : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLL
private def cover3RLLRLRLRRLLLLRRRLRRRLRRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLLTree : Tree :=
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
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false)))))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            Tree.localLeaf
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            Tree.localLeaf
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-258869541 / 100000000) false))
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
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (95 / 128)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            Tree.localLeaf
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (2169851 / 800000) false))))
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false))))))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (95 / 128), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (95 / 128)⟩ : Box) 0 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            Tree.localLeaf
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
              Tree.localLeaf
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (2169851 / 800000) false)))))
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
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLL : Exterior false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-67 / 256), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-67 / 256), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-258869541 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.split
                      (Tree.witness (-96 / 37) false)
                      (Tree.split
                        (Tree.witness (-96 / 37) false)
                        (Tree.witness (2169851 / 800000) false))))
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.witness (-258869541 / 100000000) false)))))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false)))
          (Tree.witness (-258869541 / 100000000) false))))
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
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.witness (-258869541 / 100000000) false))))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-258869541 / 100000000) false))))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLR : Exterior false false (⟨(1 / 4), (65 / 256), (-67 / 256), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (65 / 256), (-67 / 256), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRL : Exterior false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (65 / 256), (-17 / 64), (-67 / 256), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (65 / 256), (-67 / 256), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRRTree : Tree :=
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
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRR : Exterior false false (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 0 = (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-258869541 / 100000000) false)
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
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))))))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRR : Exterior false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-96 / 37) false))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLRR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRRLLLLRRRLRRRLRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRLR)

private def cover3RLLRLRLRRLLLLRRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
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
                    (Tree.witness (-96 / 37) false))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRRR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRLRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRRR)

public theorem cover3RLLRLRLRRLLLLRRRLRRRLRR_checked : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLRR

end CFM.Five.PhaseCover
