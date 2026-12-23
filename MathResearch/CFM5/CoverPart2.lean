module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover1LLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3) true)
        (Tree.witness (-64 / 15) true))
      (Tree.witness (-192 / 53) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.witness (-192 / 59) true))
            (Tree.witness (192 / 145) false)))
        (Tree.witness (47 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 9) true)
          (Tree.witness (-192 / 143) false))
        (Tree.witness (-192 / 41) true))))

private theorem cover1LLLLL : Exterior true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover1LLLLLTree (by decide +kernel)

private def cover1LLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 61) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 65) true)
            (Tree.witness (-103 / 192) true))
          (Tree.split
            (Tree.witness (-192 / 59) true)
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.witness (-29 / 64) true))))
        (Tree.witness (-96 / 29) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 4) false)
                (Tree.witness (-192 / 61) true))
              (Tree.witness (-83 / 192) true))
            (Tree.witness (-7 / 16) true)))
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.witness (-192 / 61) true)
            (Tree.split
              (Tree.witness (-192 / 59) true)
              (Tree.witness (-9 / 16) true)))))
      (Tree.witness (-23 / 48) true)))

private theorem cover1LLLLRLLL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover1LLLLRLLLTree (by decide +kernel)

private def cover1LLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-24 / 7) true))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-32 / 9) true))))
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.witness (-64 / 19) true)
        (Tree.split
          (Tree.witness (179 / 192) false)
          (Tree.witness (-19 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-96 / 25) true))
            (Tree.witness (-79 / 192) true)))
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.witness (-64 / 17) true)
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-192 / 47) true))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-48 / 11) true)))))))

private theorem cover1LLLLRLLRL : Exterior true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover1LLLLRLLRLTree (by decide +kernel)

private def cover1LLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-77 / 192) true))
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 7) true)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-32 / 9) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (-64 / 19) true)
                (Tree.split
                  (Tree.witness (-192 / 53) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 96) false)
                      (Tree.witness (-48 / 13) true))
                    (Tree.witness (43 / 192) false)))))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.witness (-32 / 9) true)
                (Tree.split
                  (Tree.witness (-64 / 17) true)
                  (Tree.witness (41 / 192) false))))))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 49) true)
                          (Tree.witness (37 / 192) false))
                        (Tree.witness (-31901933 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.witness (35 / 192) false))
                        (Tree.witness (-31901933 / 100000000) true)))))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (-37 / 96) true)))))
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (-48 / 13) true))
            (Tree.witness (-91 / 192) true))
          (Tree.witness (-31 / 64) true))
        (Tree.witness (-37 / 96) true))))

private theorem cover1LLLLRLLRR : Exterior true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover1LLLLRLLRRTree (by decide +kernel)


private theorem cover1LLLLRLLR : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLLLRLLRL) (hr.symm ▸ cover1LLLLRLLRR)


private theorem cover1LLLLRLL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLLLRLLL) (hr.symm ▸ cover1LLLLRLLR)

private def cover1LLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-24 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 29) true)
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.witness (-32 / 9) true)))
      (Tree.witness (-61 / 96) true)))

private theorem cover1LLLLRLRL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover1LLLLRLRLTree (by decide +kernel)

private def cover1LLLLRLRRLTree : Tree :=
  (Tree.witness (-4) true)

private theorem cover1LLLLRLRRL : Exterior true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover1LLLLRLRRLTree (by decide +kernel)

private def cover1LLLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 13) true)
    (Tree.split
      (Tree.witness (-48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 25) true)
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-192 / 49) true)
                            (Tree.witness (-31901933 / 100000000) true)))
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.witness (-64 / 15) true)))))
                  (Tree.witness (-4) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 25) true)
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31901933 / 100000000) true)
                          (Tree.witness (-96 / 23) true))
                        (Tree.witness (-31901933 / 100000000) true))))
                  (Tree.witness (-4) true))))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (64 / 9) false)
                        (Tree.witness (-31901933 / 100000000) true)))
                    (Tree.witness (-31901933 / 100000000) true)))
                (Tree.witness (-31901933 / 100000000) true))))
          (Tree.split
            (Tree.witness (-96 / 25) true)
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 15) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 23) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-48 / 11) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 49) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-4) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-192 / 47) true))))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.split
            (Tree.witness (-192 / 49) true)
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 23) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 23) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-48 / 11) true)))))))))

private theorem cover1LLLLRLRRRLL : Exterior true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 3 cover1LLLLRLRRRLLTree (by decide +kernel)

private def cover1LLLLRLRRRLRTree : Tree :=
  (Tree.witness (-48 / 11) true)

private theorem cover1LLLLRLRRRLR : Exterior true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 3 cover1LLLLRLRRRLRTree (by decide +kernel)


private theorem cover1LLLLRLRRRL : Exterior true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLLLRLRRRLL) (hr.symm ▸ cover1LLLLRLRRRLR)

private def cover1LLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 17) true)
        (Tree.split
          (Tree.witness (-192 / 49) true)
          (Tree.witness (-59 / 96) true)))
      (Tree.split
        (Tree.witness (-24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (-96 / 23) true))
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-24 / 5) true))
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 96) true)
                    (Tree.witness (-32 / 7) true))
                  (Tree.witness (-13 / 24) true))))))))
    (Tree.witness (-32 / 7) true))

private theorem cover1LLLLRLRRRR : Exterior true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover1LLLLRLRRRRTree (by decide +kernel)


private theorem cover1LLLLRLRRR : Exterior true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLLLRLRRRL) (hr.symm ▸ cover1LLLLRLRRRR)


private theorem cover1LLLLRLRR : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLLLRLRRL) (hr.symm ▸ cover1LLLLRLRRR)


private theorem cover1LLLLRLR : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLLLRLRL) (hr.symm ▸ cover1LLLLRLRR)


private theorem cover1LLLLRL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLLLRLL) (hr.symm ▸ cover1LLLLRLR)

private def cover1LLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.witness (-49 / 96) true)))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-19 / 32) true))))
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (-7 / 12) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-96 / 25) true))
                  (Tree.witness (-31 / 64) true)))
              (Tree.witness (47 / 48) false)))
          (Tree.witness (63 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (-47 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-11 / 24) true))
            (Tree.witness (-101 / 192) true)))))
    (Tree.split
      (Tree.witness (-29 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 127) false)
              (Tree.witness (185 / 192) false))
            (Tree.witness (-48 / 31) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 48) true)
                      (Tree.witness (-23 / 48) true))
                    (Tree.witness (-32 / 7) true))
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (-16 / 3) true)))
                (Tree.witness (-13 / 24) true)))
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 41) true)
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.witness (-131 / 192) true)))))
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.witness (-43 / 64) true))))))

private theorem cover1LLLLRR : Exterior true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1LLLLRRTree (by decide +kernel)


private theorem cover1LLLLR : Exterior true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLLLRL) (hr.symm ▸ cover1LLLLRR)


private theorem cover1LLLL : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLLLL) (hr.symm ▸ cover1LLLLR)

private def cover1LLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (163 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.witness (-48 / 11) true))
            (Tree.witness (-96 / 19) true)))
        (Tree.witness (23 / 32) false)))
    (Tree.split
      (Tree.witness (27 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-6) true)
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.witness (53 / 64) false)))
        (Tree.witness (47 / 64) false))))

private theorem cover1LLLRL : Exterior true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover1LLLRLTree (by decide +kernel)

private def cover1LLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-64 / 11) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 35) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 41) true)
                        (Tree.split
                          (Tree.witness (192 / 31) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-192 / 41) true)
                              (Tree.witness (-31901933 / 100000000) true))
                            (Tree.witness (-64 / 13) true))))
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.split
                      (Tree.witness (-64 / 13) true)
                      (Tree.witness (96 / 19) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 7) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-32 / 7) true)
                              (Tree.witness (-31901933 / 100000000) true))
                            (Tree.witness (-24 / 5) true))
                          (Tree.witness (-96 / 19) true)))
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.split
                      (Tree.witness (-192 / 41) true)
                      (Tree.split
                        (Tree.witness (-96 / 19) true)
                        (Tree.split
                          (Tree.witness (16 / 3) false)
                          (Tree.witness (-96 / 17) true)))))))
              (Tree.witness (-31901933 / 100000000) true)))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 19) true)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (-192 / 35) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 37) true)
                      (Tree.witness (-31901933 / 100000000) true))
                    (Tree.witness (-192 / 35) true))))
              (Tree.witness (-31901933 / 100000000) true)))))
      (Tree.witness (-31901933 / 100000000) true)))

private theorem cover1LLLRRL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 2 cover1LLLRRLTree (by decide +kernel)

private def cover1LLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 8) false)
        (Tree.witness (-23 / 48) true))
      (Tree.witness (-31901933 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (167 / 192) false)
            (Tree.witness (-32 / 5) true))
          (Tree.split
            (Tree.witness (13 / 16) false)
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.witness (143 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-16 / 3) true)
                        (Tree.witness (-35 / 64) true))
                      (Tree.witness (-31901933 / 100000000) true))))
                (Tree.witness (-33 / 64) true))
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 11) true)
                      (Tree.witness (-11 / 24) true))
                    (Tree.witness (-64 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 16) true)
                      (Tree.witness (-35 / 64) true))
                    (Tree.witness (-32 / 5) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-32 / 5) true))
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-48 / 7) true)))
                (Tree.witness (-41 / 96) true))))
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 13) true)
                  (Tree.split
                    (Tree.witness (55 / 64) false)
                    (Tree.witness (-192 / 107) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.split
                        (Tree.witness (-192 / 29) true)
                        (Tree.witness (-65 / 96) true))))
                  (Tree.witness (-2 / 3) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 48) true)
                    (Tree.witness (-192 / 25) true))
                  (Tree.witness (49 / 64) false))
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.witness (-121 / 192) true)))))))
      (Tree.split
        (Tree.witness (139 / 192) false)
        (Tree.witness (-1 / 2) true))))

private theorem cover1LLLRRR : Exterior true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1LLLRRRTree (by decide +kernel)


private theorem cover1LLLRR : Exterior true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLLRRL) (hr.symm ▸ cover1LLLRRR)


private theorem cover1LLLR : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLLRL) (hr.symm ▸ cover1LLLRR)


private theorem cover1LLL : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLLL) (hr.symm ▸ cover1LLLR)

private def cover1LLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 192) true)
          (Tree.split
            (Tree.witness (-96 / 23) true)
            (Tree.witness (-1 / 16) true)))
        (Tree.split
          (Tree.witness (-13 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.witness (-24 / 5) true))
            (Tree.witness (55 / 192) false))))
      (Tree.split
        (Tree.witness (-192 / 43) true)
        (Tree.split
          (Tree.witness (-13 / 96) true)
          (Tree.witness (-96 / 19) true)))))

private theorem cover1LLRLLL : Exterior true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 cover1LLRLLLTree (by decide +kernel)

private def cover1LLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-4) true)
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.witness (-192 / 125) false))))
      (Tree.witness (-96 / 65) false))
    (Tree.witness (-96 / 19) true))

private theorem cover1LLRLLRL : Exterior true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 3 cover1LLRLLRLTree (by decide +kernel)

private def cover1LLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 35) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 29) false)
          (Tree.split
            (Tree.witness (61 / 192) false)
            (Tree.witness (12 / 7) false)))
        (Tree.witness (-96 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.witness (192 / 115) false))
            (Tree.witness (-149 / 192) true)))
        (Tree.witness (-32 / 5) true))
      (Tree.split
        (Tree.witness (64 / 35) false)
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.witness (96 / 59) false))
            (Tree.witness (8 / 5) false))))))

private theorem cover1LLRLLRRLL : Exterior true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover1LLRLLRRLLTree (by decide +kernel)

private def cover1LLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 7) true)
            (Tree.witness (61 / 192) false))
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 3) false)
                  (Tree.split
                    (Tree.witness (-192 / 35) true)
                    (Tree.witness (67 / 192) false)))
                (Tree.witness (11 / 32) false))
              (Tree.witness (-64 / 11) true))))
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.witness (1 / 3) false))))
      (Tree.witness (-32 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (192 / 113) false))
                (Tree.witness (61 / 192) false)))
            (Tree.witness (59 / 192) false)))
        (Tree.witness (29 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 16) false)
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.witness (-96 / 17) true))))
        (Tree.split
          (Tree.witness (53 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.witness (-6) true))
            (Tree.witness (9 / 32) false))))))

private theorem cover1LLRLLRRLRL : Exterior true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover1LLRLLRRLRLTree (by decide +kernel)

private def cover1LLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.witness (-145 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 17) true)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-49 / 64) true))))
          (Tree.witness (-51 / 64) true))
        (Tree.witness (-149 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 11) true)
          (Tree.witness (-79 / 96) true))
        (Tree.witness (-151 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 115) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 37) false)
                (Tree.witness (-49 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 96) false)
                  (Tree.witness (-19 / 24) true))
                (Tree.witness (-149 / 192) true)))
            (Tree.witness (21 / 64) false))
          (Tree.witness (-25 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.witness (192 / 125) false)))
              (Tree.witness (-64 / 11) true))
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (-64 / 9) true)))
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.witness (192 / 121) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 48) true)
                    (Tree.witness (31 / 96) false))
                  (Tree.witness (-77 / 96) true))
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (-192 / 119) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 96) false)
                  (Tree.witness (96 / 59) false))
                (Tree.witness (59 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 25) true)
                  (Tree.split
                    (Tree.witness (-192 / 25) true)
                    (Tree.split
                      (Tree.witness (8 / 5) false)
                      (Tree.witness (-64 / 9) true))))
                (Tree.split
                  (Tree.witness (55 / 192) false)
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.split
                      (Tree.witness (-51 / 64) true)
                      (Tree.split
                        (Tree.witness (-8) true)
                        (Tree.witness (-79 / 96) true))))))))
          (Tree.witness (-155 / 192) true)))))

private theorem cover1LLRLLRRLRR : Exterior true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover1LLRLLRRLRRTree (by decide +kernel)


private theorem cover1LLRLLRRLR : Exterior true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1LLRLLRRLRL) (hr.symm ▸ cover1LLRLLRRLRR)


private theorem cover1LLRLLRRL : Exterior true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LLRLLRRLL) (hr.symm ▸ cover1LLRLLRRLR)

private def cover1LLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-6) true)
    (Tree.split
      (Tree.witness (-64 / 11) true)
      (Tree.split
        (Tree.witness (-96 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (-12 / 7) false)))
          (Tree.witness (-192 / 31) true)))))

private theorem cover1LLRLLRRR : Exterior true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover1LLRLLRRRTree (by decide +kernel)


private theorem cover1LLRLLRR : Exterior true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover1LLRLLRRL) (hr.symm ▸ cover1LLRLLRRR)


private theorem cover1LLRLLR : Exterior true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover1LLRLLRL) (hr.symm ▸ cover1LLRLLRR)


private theorem cover1LLRLL : Exterior true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRLLL) (hr.symm ▸ cover1LLRLLR)

private def cover1LLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 25) true)
            (Tree.witness (5 / 16) false))
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.split
              (Tree.witness (1 / 3) false)
              (Tree.split
                (Tree.witness (-64 / 15) true)
                (Tree.witness (21 / 64) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.witness (-73 / 96) true)))
            (Tree.witness (13 / 48) false))
          (Tree.witness (-73 / 96) true)))
      (Tree.split
        (Tree.witness (-192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 13) true)
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.split
                (Tree.witness (-192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (49 / 192) false))
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.witness (17 / 64) false))))))
          (Tree.split
            (Tree.witness (-24 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 39) false)
                    (Tree.witness (1 / 4) false))
                  (Tree.witness (-192 / 119) false))
                (Tree.witness (-13 / 16) true))
              (Tree.witness (-96 / 17) true))))))
    (Tree.split
      (Tree.witness (55 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 48) true)
              (Tree.witness (-1 / 6) true))
            (Tree.witness (-1 / 6) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 5) true)
                (Tree.witness (13 / 48) false))
              (Tree.witness (-192 / 37) true))
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (-11 / 64) true))))
        (Tree.split
          (Tree.witness (25 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (11 / 48) false))
                  (Tree.witness (-192 / 31) true))
                (Tree.witness (15 / 64) false)))
            (Tree.witness (5 / 24) false))))))

private theorem cover1LLRLRL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 cover1LLRLRLTree (by decide +kernel)

private def cover1LLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 131) false)
        (Tree.witness (-51 / 64) true))
      (Tree.split
        (Tree.witness (-48 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.witness (-16 / 3) true))
            (Tree.witness (-12 / 7) false))
          (Tree.witness (-19 / 24) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (-48 / 31) false))
                (Tree.witness (5 / 16) false)))
            (Tree.witness (9 / 32) false))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.witness (19 / 64) false))
                  (Tree.witness (-163 / 192) true))
                (Tree.witness (-5 / 6) true)))))
        (Tree.split
          (Tree.witness (9 / 32) false)
          (Tree.witness (-163 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 35) true)
                (Tree.witness (-64 / 39) false))
              (Tree.witness (-96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.split
                    (Tree.witness (-192 / 115) false)
                    (Tree.witness (55 / 192) false)))
                (Tree.witness (25 / 96) false))
              (Tree.witness (-48 / 7) true)))
          (Tree.witness (-192 / 109) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 4) false)
                  (Tree.witness (-169 / 192) true))
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-64 / 35) false))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-192 / 107) false))
                (Tree.witness (5 / 24) false))))
          (Tree.split
            (Tree.witness (-29 / 32) true)
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.witness (-16 / 9) false)))))))

private theorem cover1LLRLRR : Exterior true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover1LLRLRRTree (by decide +kernel)


private theorem cover1LLRLR : Exterior true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1LLRLRL) (hr.symm ▸ cover1LLRLRR)


private theorem cover1LLRL : Exterior true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1LLRLL) (hr.symm ▸ cover1LLRLR)

private def cover1LLRRLTree : Tree :=
  (Tree.witness (-64 / 7) true)

private theorem cover1LLRRL : Exterior true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover1LLRRLTree (by decide +kernel)

private def cover1LLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 31) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-6) true)
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.witness (64 / 15) false)))
          (Tree.split
            (Tree.witness (-96 / 13) true)
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) false)
                  (Tree.split
                    (Tree.witness (-64 / 7) true)
                    (Tree.witness (4) false)))
                (Tree.witness (-96 / 11) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 31) true)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-64 / 9) true))
                (Tree.witness (-96 / 13) true))))
          (Tree.witness (-192 / 25) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 32) false)
        (Tree.split
          (Tree.witness (61 / 96) false)
          (Tree.witness (-8) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-8) true)
              (Tree.witness (24 / 7) false))
            (Tree.witness (-31901933 / 100000000) true))))))

private theorem cover1LLRRRLL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 cover1LLRRRLLTree (by decide +kernel)

private def cover1LLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 64) false)
                    (Tree.witness (-19 / 96) true))
                  (Tree.witness (-7 / 32) true))
                (Tree.split
                  (Tree.witness (-192 / 25) true)
                  (Tree.witness (-13 / 64) true))))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 19) true)
                  (Tree.witness (-17 / 64) true)))))
          (Tree.witness (-15 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 7) true)
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (-8) true)))
                (Tree.witness (-96 / 13) true)))
            (Tree.witness (-48 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-192 / 23) true))
                  (Tree.witness (-41 / 192) true))))
            (Tree.witness (-47 / 192) true)))))
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-31901933 / 100000000) true)))))

private theorem cover1LLRRRLR : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 3 cover1LLRRRLRTree (by decide +kernel)


private theorem cover1LLRRRL : Exterior true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLRRRLL) (hr.symm ▸ cover1LLRRRLR)

private def cover1LLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 7) true)
        (Tree.split
          (Tree.witness (-96 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 35) false)
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.split
                  (Tree.witness (-96 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 103) false)
                        (Tree.witness (-71 / 96) true))
                      (Tree.split
                        (Tree.witness (-96 / 11) true)
                        (Tree.witness (-127 / 192) true)))
                    (Tree.witness (-64 / 33) false)))))
            (Tree.witness (-2) false))))
      (Tree.split
        (Tree.witness (-192 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.witness (-64 / 7) true))))
              (Tree.witness (-91 / 192) true))
            (Tree.witness (-64 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.witness (-48 / 5) true))
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-12) true))))
              (Tree.witness (-15 / 32) true))
            (Tree.witness (-64 / 5) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8) true)
                    (Tree.split
                      (Tree.witness (35 / 192) false)
                      (Tree.witness (-96 / 11) true)))
                  (Tree.witness (-192 / 97) false)))
              (Tree.witness (-48 / 5) true)))
          (Tree.witness (-192 / 95) false)))
      (Tree.witness (-25000000 / 319601) true)))

private theorem cover1LLRRRR : Exterior true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1LLRRRRTree (by decide +kernel)


private theorem cover1LLRRR : Exterior true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LLRRRL) (hr.symm ▸ cover1LLRRRR)


private theorem cover1LLRR : Exterior true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1LLRRL) (hr.symm ▸ cover1LLRRR)


private theorem cover1LLR : Exterior true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1LLRL) (hr.symm ▸ cover1LLRR)


private theorem cover1LL : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover1LLL) (hr.symm ▸ cover1LLR)

public theorem cover1LL_checked : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover1LL
private def cover3RLLRLRLRLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-61 / 192) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRL : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRRL_checked : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRL
private def cover3RLLRLRLRLLLLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (5 / 32) false))))
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-32) true))))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-31901933 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (192 / 67) false))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 67) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (192 / 67) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32) true)
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (-192 / 5) true)))
                      (Tree.witness (-32) true))
                    (Tree.split
                      (Tree.witness (192 / 67) false)
                      (Tree.split
                        (Tree.witness (192 / 67) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (192 / 67) false)))))
                  (Tree.witness (48 / 17) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.witness (-192 / 5) true)
                        (Tree.witness (7642543 / 50000000) false)))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 67) false)
                        (Tree.witness (-31901933 / 100000000) true))
                      (Tree.witness (-192 / 5) true))
                    (Tree.witness (48 / 17) false)))))
            (Tree.split
              (Tree.witness (32 / 11) false)
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (5 / 32) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRLLL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (48 / 17) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (48 / 17) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRLLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRLL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (31 / 192) false)
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLLRRRRRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRLR)

public theorem cover3RLLRLRLRLLLLRRRRRL_checked : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRL
private def cover3RLLRLRLRLLLLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-48) true))))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-258869541 / 100000000) false))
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
                  (Tree.witness (-48) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRRRRRL_checked : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRL
private def cover3RLLRLRLRLLLLRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRRRRRRL_checked : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRL
private def cover3RLLRLRLRLLLLRRRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (-25000000 / 319601) true))))
      (Tree.witness (-31901933 / 100000000) true)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRLLLL : Exterior false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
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
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (5 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-48) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.witness (-48) true)
                          (Tree.witness (7642543 / 50000000) false)))
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.witness (64 / 23) false))
                        (Tree.witness (2169851 / 800000) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64) true)
                          (Tree.witness (5 / 32) false))
                        (Tree.split
                          (Tree.witness (-48) true)
                          (Tree.witness (2169851 / 800000) false)))))))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-64) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (5 / 32) false)
                            (Tree.witness (-25000000 / 319601) true))
                          (Tree.witness (5 / 32) false)))
                      (Tree.witness (7642543 / 50000000) false)))))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 23) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (64 / 23) false))
              (Tree.witness (7642543 / 50000000) false)))))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRLLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRLLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-25000000 / 319601) true))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-25000000 / 319601) true))
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.split
                        (Tree.witness (96 / 35) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-31901933 / 100000000) true)
                            (Tree.witness (5 / 32) false))
                          (Tree.witness (2169851 / 800000) false)))))
                  (Tree.witness (96 / 35) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (2169851 / 800000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRLLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRLR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRL_checked : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRLTree (by decide +kernel)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRL_checked : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-64) true)))
                (Tree.witness (-64) true)))
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (96 / 35) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64) true)
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (96 / 35) false))
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (2169851 / 800000) false)))))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (96 / 35) false))
            (Tree.witness (2169851 / 800000) false)))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true)))
                (Tree.witness (-64) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true)))))
            (Tree.witness (-64) true)))
        (Tree.witness (-64) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (96 / 35) false))
              (Tree.witness (96 / 35) false))))
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (2169851 / 800000) false))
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
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-64) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (96 / 35) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-64) true))
                (Tree.witness (7642543 / 50000000) false)))))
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
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (-25000000 / 319601) true))
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.witness (-64 / 25) false)
                  (Tree.split
                    (Tree.witness (-64 / 25) false)
                    (Tree.witness (-64) true))))
              (Tree.witness (96 / 35) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-64 / 25) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-205 / 256), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-205 / 256), (23 / 32), (93 / 128)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-64 / 25) false)))
          (Tree.witness (-64) true))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-64) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-64) true)))))
      (Tree.witness (-258869541 / 100000000) false))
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
                    (Tree.witness (-64 / 25) false)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 35) false)
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (96 / 35) false))))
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
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-64 / 25) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (185 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (185 / 256)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (96 / 35) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-64) true)))
      (Tree.witness (-25000000 / 319601) true))
    (Tree.split
      (Tree.witness (96 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) false)
            (Tree.split
              (Tree.witness (96 / 35) false)
              (Tree.witness (-258869541 / 100000000) false)))
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.witness (2169851 / 800000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (185 / 256), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (185 / 256), (93 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (185 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (185 / 256), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-205 / 256), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-205 / 256), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRRTree : Tree :=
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

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (93 / 128), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLLR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL_checked : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (-31901933 / 100000000) true))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLLTree : Tree :=
  (Tree.split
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
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (-25000000 / 319601) true))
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
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (7642543 / 50000000) false))))))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (-61 / 192) true))))
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-31901933 / 100000000) true))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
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
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-25000000 / 319601) true)
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (-25000000 / 319601) true)))))
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.witness (-25000000 / 319601) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25000000 / 319601) true)
                        (Tree.split
                          (Tree.witness (2169851 / 800000) false)
                          (Tree.witness (-25000000 / 319601) true)))
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (-25000000 / 319601) true)))))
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
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-25000000 / 319601) true)))
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-25000000 / 319601) true)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLR : Exterior false false (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(31 / 128), (63 / 256), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRLTree : Tree :=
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
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
            (Tree.witness (2169851 / 800000) false)))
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
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-25000000 / 319601) true)))
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (2169851 / 800000) false))))))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-25000000 / 319601) true))
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false)))))))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              Tree.localLeaf))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-25000000 / 319601) true))
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              Tree.localLeaf)))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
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
                (Tree.witness (-25000000 / 319601) true)))
            (Tree.witness (-25000000 / 319601) true)))))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLL : Exterior false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (7642543 / 50000000) false)))))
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
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRL : Exterior false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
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
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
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
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))))))))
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

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRL : Exterior false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-803 / 1024), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-803 / 1024), (47 / 64), (377 / 512)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25000000 / 319601) true)))))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false)))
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
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (7642543 / 50000000) false)))))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRR : Exterior false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-803 / 1024), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-803 / 1024), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRR : Exterior false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by
  have hl : left (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 2 = (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-803 / 1024), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 2 = (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-803 / 1024), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLR : Exterior false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by
  have hl : left (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 = (⟨(253 / 1024), (127 / 512), (-137 / 512), (-273 / 1024), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 = (⟨(253 / 1024), (127 / 512), (-273 / 1024), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLL : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 = (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 = (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-25000000 / 319601) true)
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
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
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRL : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (377 / 512), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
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
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRL : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (377 / 512)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (377 / 512)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRLTree : Tree :=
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
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-25000000 / 319601) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (7642543 / 50000000) false))
        Tree.localLeaf))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRL : Exterior false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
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
                (Tree.witness (2169851 / 800000) false))))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        Tree.localLeaf))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-25000000 / 319601) true)))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-25000000 / 319601) true)))))
            (Tree.witness (-25000000 / 319601) true))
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
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-25000000 / 319601) true))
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
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (-25000000 / 319601) true))))
                  (Tree.witness (2169851 / 800000) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-25000000 / 319601) true))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                Tree.localLeaf)
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        Tree.localLeaf)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRR : Exterior false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) 0 = (⟨(63 / 256), (253 / 1024), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) 0 = (⟨(253 / 1024), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (377 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 3 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (377 / 512), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-401 / 512), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-401 / 512), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLRTree : Tree :=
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
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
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
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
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
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                Tree.localLeaf)))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLR : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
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
                Tree.localLeaf)
              (Tree.witness (-25000000 / 319601) true))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                Tree.localLeaf)))
          (Tree.witness (2169851 / 800000) false))))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (189 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (189 / 256), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-201 / 256), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-201 / 256), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (-25000000 / 319601) true))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (95 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (95 / 128), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRRR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR_checked : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR
private def cover3RLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))))
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-192 / 155) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (-96 / 89) true))
          (Tree.witness (-48 / 43) true)))
      (Tree.witness (5 / 64) false)))

private theorem cover3RLLRR : Exterior false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover3RLLRRTree (by decide +kernel)

public theorem cover3RLLRR_checked : Exterior false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover3RLLRR
private def cover3RLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 192) false)
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (-19 / 32) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-67 / 96) true)))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-11 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-73 / 96) true))))
            (Tree.witness (7642543 / 50000000) false)))))
    (Tree.witness (3 / 32) false))

private theorem cover3RLR : Exterior false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 cover3RLRTree (by decide +kernel)

public theorem cover3RLR_checked : Exterior false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover3RLR

end CFM.Five.PhaseCover
