module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover0RLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-103 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (24 / 5) false))
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-37 / 64) true)))
        (Tree.witness (-13 / 24) true)))
    (Tree.witness (-39 / 64) true))

private theorem cover0RLL : Exterior true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 cover0RLLTree (by decide +kernel)

private def cover0RLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 64) false)
          (Tree.witness (-41 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) false)
              (Tree.witness (-49 / 96) true))
            (Tree.witness (2169851 / 800000) false))
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (2169851 / 800000) false))))
      (Tree.split
        (Tree.witness (-33 / 64) true)
        (Tree.split
          (Tree.witness (49 / 96) false)
          (Tree.witness (-9 / 16) true))))
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.witness (79 / 192) false)
        (Tree.split
          (Tree.witness (77 / 192) false)
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.witness (32 / 13) false))))))

private theorem cover0RLRLLL : Exterior true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 cover0RLRLLLTree (by decide +kernel)

private def cover0RLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-95 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-73 / 96) true)))
            (Tree.witness (-127 / 192) true)))))
    (Tree.witness (-39 / 64) true))

private theorem cover0RLRLLRL : Exterior true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 3 cover0RLRLLRLTree (by decide +kernel)

private def cover0RLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 64) true)
                      (Tree.witness (-25000000 / 319601) true))
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-25000000 / 319601) true))))
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-25000000 / 319601) true))))
        (Tree.witness (-101 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.witness (-25000000 / 319601) true)))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.witness (-37 / 64) true))
              (Tree.witness (64) true)))))))

private theorem cover0RLRLLRRLL : Exterior true true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover0RLRLLRRLLTree (by decide +kernel)

private def cover0RLRLLRRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-25000000 / 319601) true)
                            (Tree.split
                              (Tree.witness (-55 / 64) true)
                              (Tree.witness (-25000000 / 319601) true)))
                          (Tree.split
                            (Tree.witness (2169851 / 800000) false)
                            (Tree.witness (-89 / 96) true)))
                        (Tree.witness (-109 / 192) true))))
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-29 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.split
                            (Tree.witness (2169851 / 800000) false)
                            (Tree.witness (-258869541 / 100000000) false)))
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.witness (2169851 / 800000) false)))
                      (Tree.witness (-96) true)))
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96) true)
                          (Tree.witness (2169851 / 800000) false))
                        (Tree.witness (2169851 / 800000) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.witness (2169851 / 800000) false))
                        (Tree.witness (2169851 / 800000) false))))
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (2169851 / 800000) false))
                (Tree.witness (192 / 73) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-258869541 / 100000000) false)))
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (192 / 73) false))))

private theorem cover0RLRLLRRLR : Exterior true true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover0RLRLLRRLRTree (by decide +kernel)


private theorem cover0RLRLLRRL : Exterior true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLRLLRRLL) (hr.symm ▸ cover0RLRLLRRLR)

private def cover0RLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-49 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 96) true)
        (Tree.witness (192 / 77) false))
      (Tree.witness (-53 / 96) true)))

private theorem cover0RLRLLRRR : Exterior true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover0RLRLLRRRTree (by decide +kernel)


private theorem cover0RLRLLRR : Exterior true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RLRLLRRL) (hr.symm ▸ cover0RLRLLRRR)


private theorem cover0RLRLLR : Exterior true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RLRLLRL) (hr.symm ▸ cover0RLRLLRR)


private theorem cover0RLRLL : Exterior true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RLRLLL) (hr.symm ▸ cover0RLRLLR)

private def cover0RLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (8 / 7) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-121 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 5) false)
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (2169851 / 800000) false)))
          (Tree.witness (32 / 11) false))
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (-43 / 64) true))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (64 / 27) false))))

private theorem cover0RLRLR : Exterior true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover0RLRLRTree (by decide +kernel)


private theorem cover0RLRL : Exterior true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RLRLL) (hr.symm ▸ cover0RLRLR)

private def cover0RLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.witness (1 / 3) false))
      (Tree.witness (-125 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.witness (79 / 192) false))
      (Tree.split
        (Tree.witness (-73 / 96) true)
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-83 / 96) true)))))

private theorem cover0RLRR : Exterior true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover0RLRRTree (by decide +kernel)


private theorem cover0RLR : Exterior true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0RLRL) (hr.symm ▸ cover0RLRR)


private theorem cover0RL : Exterior true true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover0RLL) (hr.symm ▸ cover0RLR)

private def cover0RRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-7 / 192) false))
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (127 / 192) false)))
            (Tree.witness (-61 / 96) true))))
      (Tree.split
        (Tree.witness (-19 / 192) false)
        (Tree.split
          (Tree.witness (-5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 32) false)
                (Tree.split
                  (Tree.witness (-5 / 48) false)
                  (Tree.witness (2 / 3) false)))
              (Tree.witness (-11 / 96) false))
            (Tree.witness (-115 / 192) true)))))
    (Tree.witness (-43 / 64) true))

private theorem cover0RRL : Exterior true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 cover0RRLTree (by decide +kernel)

private def cover0RRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (-41 / 64) true)))
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (-65 / 96) true))))
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-65 / 96) true)))
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-13 / 16) true))
              (Tree.witness (-55 / 64) true))
            (Tree.witness (-49 / 64) true))))
      (Tree.witness (-49 / 64) true))
    (Tree.witness (-35 / 48) true))

private theorem cover0RRRLLLL : Exterior true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 3 cover0RRRLLLLTree (by decide +kernel)

private def cover0RRRLLLRLLTree : Tree :=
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
                      (Tree.witness (-145 / 192) true)
                      (Tree.witness (-25000000 / 319601) true))
                    (Tree.witness (-258869541 / 100000000) false)))
                (Tree.witness (-29 / 48) true))
              (Tree.witness (192) true))
            (Tree.witness (-258869541 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (-11 / 16) true))
              (Tree.witness (192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-21 / 32) true)))
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (-67 / 96) true))))))
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.witness (192 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.witness (-192 / 73) false))
          (Tree.witness (-149 / 192) true)))
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover0RRRLLLRLL : Exterior true true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover0RRRLLLRLLTree (by decide +kernel)

private def cover0RRRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.witness (-95 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-161 / 192) true)
                          (Tree.witness (-258869541 / 100000000) false))
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.witness (-21 / 32) true))
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.split
                        (Tree.witness (8 / 3) false)
                        (Tree.witness (-258869541 / 100000000) false)))))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-15 / 16) true))
                      (Tree.witness (2169851 / 800000) false))))
                (Tree.witness (-187 / 192) true)))))
        (Tree.witness (-91 / 96) true))
      (Tree.witness (-29 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.witness (-161 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (-151 / 192) true)))
        (Tree.witness (-175 / 192) true))))

private theorem cover0RRRLLLRLRLL : Exterior true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) 3 cover0RRRLLLRLRLLTree (by decide +kernel)

private def cover0RRRLLLRLRLRTree : Tree :=
  (Tree.split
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
                      (Tree.witness (-192 / 73) false)
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.witness (-192 / 73) false))
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.witness (-95 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 3) false)
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.witness (-258869541 / 100000000) false)))
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (64) true))
                (Tree.witness (-8 / 3) false))
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-192 / 71) false))))
            (Tree.witness (-5 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 35) false)
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-192 / 73) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 19) false)
                (Tree.witness (32) true))
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.witness (-2 / 3) true))
                  (Tree.split
                    (Tree.witness (-96 / 35) false)
                    (Tree.witness (32 / 13) false)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-161 / 192) true)))
          (Tree.witness (-64 / 23) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-23 / 24) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (96 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-64 / 23) false))
              (Tree.witness (8 / 3) false))
            (Tree.witness (64 / 25) false)))
        (Tree.split
          (Tree.witness (-15 / 16) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-3) false)
              (Tree.witness (-1) true)))))))

private theorem cover0RRRLLLRLRLR : Exterior true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) 3 cover0RRRLLLRLRLRTree (by decide +kernel)


private theorem cover0RRRLLLRLRL : Exterior true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover0RRRLLLRLRLL) (hr.symm ▸ cover0RRRLLLRLRLR)

private def cover0RRRLLLRLRRTree : Tree :=
  (Tree.witness (-59 / 64) true)

private theorem cover0RRRLLLRLRR : Exterior true true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover0RRRLLLRLRRTree (by decide +kernel)


private theorem cover0RRRLLLRLR : Exterior true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0RRRLLLRLRL) (hr.symm ▸ cover0RRRLLLRLRR)


private theorem cover0RRRLLLRL : Exterior true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RRRLLLRLL) (hr.symm ▸ cover0RRRLLLRLR)

private def cover0RRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.witness (-17 / 24) true)))))
          (Tree.witness (-133 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (101 / 192) false))
            (Tree.witness (-13 / 16) true))
          (Tree.witness (-19 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.split
                  (Tree.witness (-8 / 3) false)
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (-192 / 61) false)))
          (Tree.witness (-137 / 192) true))))
    (Tree.split
      (Tree.witness (-31 / 48) true)
      (Tree.witness (-53 / 64) true)))

private theorem cover0RRRLLLRR : Exterior true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover0RRRLLLRRTree (by decide +kernel)


private theorem cover0RRRLLLR : Exterior true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0RRRLLLRL) (hr.symm ▸ cover0RRRLLLRR)


private theorem cover0RRRLLL : Exterior true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0RRRLLLL) (hr.symm ▸ cover0RRRLLLR)

private def cover0RRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 48) false)
        (Tree.witness (-73 / 96) true))
      (Tree.split
        (Tree.witness (53 / 96) false)
        (Tree.witness (-77 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 67) false)
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.witness (95 / 192) false)))
          (Tree.witness (49 / 96) false))
        (Tree.witness (-59 / 64) true))))

private theorem cover0RRRLLR : Exterior true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0RRRLLRTree (by decide +kernel)


private theorem cover0RRRLL : Exterior true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRRLLL) (hr.symm ▸ cover0RRRLLR)

private def cover0RRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-47 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (8 / 3) false))))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 37) false)
                    (Tree.witness (-43 / 48) true))
                  (Tree.witness (64 / 25) false))
                (Tree.witness (-13 / 16) true)))
            (Tree.witness (-89 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 73) false)
                (Tree.witness (-83 / 96) true))
              (Tree.witness (192 / 79) false))
            (Tree.witness (-185 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 48) true)
        (Tree.witness (-41 / 48) true))
      (Tree.witness (-1) true)))

private theorem cover0RRRLR : Exterior true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover0RRRLRTree (by decide +kernel)


private theorem cover0RRRL : Exterior true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RRRLL) (hr.symm ▸ cover0RRRLR)

private def cover0RRRRTree : Tree :=
  (Tree.witness (-149 / 192) true)

private theorem cover0RRRR : Exterior true true (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover0RRRRTree (by decide +kernel)


private theorem cover0RRR : Exterior true true (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0RRRL) (hr.symm ▸ cover0RRRR)


private theorem cover0RR : Exterior true true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover0RRL) (hr.symm ▸ cover0RRR)


private theorem cover0R : Exterior true true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover0RL) (hr.symm ▸ cover0RR)

public theorem cover0R_checked : Exterior true true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover0R
private def cover2RLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (67 / 192) false))
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-3 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (11 / 32) false)
                (Tree.witness (2169851 / 800000) false))))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.split
        (Tree.witness (23 / 64) false)
        (Tree.split
          (Tree.witness (11 / 32) false)
          (Tree.witness (16 / 7) false))))
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (11 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 19) false)
                    (Tree.witness (-85 / 192) true))
                  (Tree.witness (-7 / 16) true)))
              (Tree.witness (9 / 32) false))
            (Tree.witness (-11 / 24) true))))))

private theorem cover2RLLLLL : Exterior false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RLLLLLTree (by decide +kernel)

private def cover2RLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.witness (192 / 71) false))
        (Tree.witness (-85 / 192) true))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192) true)
        (Tree.split
          (Tree.witness (-192) true)
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.witness (64) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-64 / 23) false)))
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (192) true))))
              (Tree.witness (-73 / 192) true))
            (Tree.witness (-64 / 23) false)))
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.witness (32) true))))))

private theorem cover2RLLLLRLLL : Exterior false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLLLRLLLTree (by decide +kernel)

private def cover2RLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-3 / 8) true)))
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (192 / 73) false)))

private theorem cover2RLLLLRLLRL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLRLLRLTree (by decide +kernel)

private def cover2RLLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (192 / 73) false)))
          (Tree.split
            (Tree.witness (-96 / 35) false)
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (32 / 13) false)))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-1) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (8 / 3) false)))))
    (Tree.witness (192 / 77) false))

private theorem cover2RLLLLRLLRRL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 3 cover2RLLLLRLLRRLTree (by decide +kernel)

private def cover2RLLLLRLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.witness (96 / 37) false))
            (Tree.witness (96 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 35) false)
              (Tree.split
                (Tree.witness (64 / 25) false)
                (Tree.witness (-8 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 25) false)
                (Tree.witness (-8 / 3) false))
              (Tree.witness (64 / 25) false)))))
      (Tree.witness (64 / 25) false))
    (Tree.witness (64 / 25) false))

private theorem cover2RLLLLRLLRRRLLLL : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) 3 cover2RLLLLRLLRRRLLLLTree (by decide +kernel)

private def cover2RLLLLRLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 23) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.witness (-71 / 192) true))
                  (Tree.witness (-73 / 192) true))
                (Tree.witness (-192 / 71) false)))
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-64 / 23) false))))
          (Tree.witness (-3 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 37) false)
          (Tree.witness (-3 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 192) true)
                      (Tree.witness (64 / 25) false))
                    (Tree.witness (48 / 19) false)))
                (Tree.witness (-96 / 35) false))
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (-48 / 17) false)))
            (Tree.witness (32 / 13) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-48 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.witness (-3 / 8) true))
                (Tree.witness (-192 / 65) false)))
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 77) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.witness (192 / 79) false))
                    (Tree.witness (-3 / 8) true)))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (192 / 77) false))
            (Tree.witness (-77 / 192) true))
          (Tree.witness (-13 / 32) true)))
      (Tree.split
        (Tree.witness (64 / 25) false)
        (Tree.split
          (Tree.witness (64 / 25) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (192 / 77) false))
            (Tree.witness (192 / 77) false))))))

private theorem cover2RLLLLRLLRRRLLLR : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 cover2RLLLLRLLRRRLLLRTree (by decide +kernel)


private theorem cover2RLLLLRLLRRRLLL : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLRLLRRRLLLL) (hr.symm ▸ cover2RLLLLRLLRRRLLLR)

private def cover2RLLLLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 71) false)
      (Tree.split
        (Tree.witness (-64 / 23) false)
        (Tree.split
          (Tree.witness (48 / 19) false)
          (Tree.witness (-8 / 3) false))))
    (Tree.witness (-3) false))

private theorem cover2RLLLLRLLRRRLLR : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover2RLLLLRLLRRRLLRTree (by decide +kernel)


private theorem cover2RLLLLRLLRRRLL : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLRLLRRRLLL) (hr.symm ▸ cover2RLLLLRLLRRRLLR)

private def cover2RLLLLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.split
              (Tree.witness (96 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 77) false)
                    (Tree.split
                      (Tree.witness (192 / 77) false)
                      (Tree.witness (19 / 192) false)))
                  (Tree.witness (48 / 19) false))
                (Tree.witness (48 / 19) false))))
          (Tree.witness (192 / 73) false))
        (Tree.witness (96 / 37) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 19) false)
            (Tree.witness (-192 / 187) true))
          (Tree.witness (-24 / 23) true))
        (Tree.witness (32 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 179) true)
                (Tree.witness (32 / 13) false))
              (Tree.split
                (Tree.witness (-12 / 11) true)
                (Tree.split
                  (Tree.witness (-192 / 67) false)
                  (Tree.witness (-192 / 173) true))))
            (Tree.witness (-192 / 181) true))
          (Tree.witness (-96 / 89) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 65) false)
                  (Tree.witness (192 / 77) false))
                (Tree.witness (192 / 77) false)))
            (Tree.witness (-48 / 17) false))
          (Tree.split
            (Tree.witness (96 / 37) false)
            (Tree.witness (-32 / 29) true))))))

private theorem cover2RLLLLRLLRRRLR : Exterior false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 cover2RLLLLRLLRRRLRTree (by decide +kernel)


private theorem cover2RLLLLRLLRRRL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLRLLRRRLL) (hr.symm ▸ cover2RLLLLRLLRRRLR)

private def cover2RLLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 79) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.witness (32 / 13) false))
          (Tree.witness (32 / 13) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 5) false)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-48 / 17) false))
            (Tree.split
              (Tree.witness (192 / 79) false)
              (Tree.witness (-32 / 11) false)))
          (Tree.witness (16 / 7) false))))
    (Tree.witness (12 / 5) false))

private theorem cover2RLLLLRLLRRRR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLLLLRLLRRRRTree (by decide +kernel)


private theorem cover2RLLLLRLLRRR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLRLLRRRL) (hr.symm ▸ cover2RLLLLRLLRRRR)


private theorem cover2RLLLLRLLRR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLRLLRRL) (hr.symm ▸ cover2RLLLLRLLRRR)


private theorem cover2RLLLLRLLR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLRLLRL) (hr.symm ▸ cover2RLLLLRLLRR)


private theorem cover2RLLLLRLL : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLRLLL) (hr.symm ▸ cover2RLLLLRLLR)

private def cover2RLLLLRLRTree : Tree :=
  (Tree.witness (64 / 29) false)

private theorem cover2RLLLLRLR : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLLLLRLRTree (by decide +kernel)


private theorem cover2RLLLLRL : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLRLL) (hr.symm ▸ cover2RLLLLRLR)

private def cover2RLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.witness (-31901933 / 100000000) true))))
        (Tree.witness (-41 / 96) true))
      (Tree.witness (-31901933 / 100000000) true)))

private theorem cover2RLLLLRRLL : Exterior false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLLLRRLLTree (by decide +kernel)

private def cover2RLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 48) true)
      (Tree.witness (-79 / 192) true))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover2RLLLLRRLRL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLRRLRLTree (by decide +kernel)

private def cover2RLLLLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 65) false)
        (Tree.split
          (Tree.witness (-3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 21) false)
              (Tree.witness (-77 / 192) true))
            (Tree.witness (-48 / 17) false))))
      (Tree.witness (-35 / 96) true)))

private theorem cover2RLLLLRRLRRLLL : Exterior false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover2RLLLLRRLRRLLLTree (by decide +kernel)

private def cover2RLLLLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (17 / 192) false)
                        (Tree.witness (-71 / 192) true))
                      (Tree.witness (-37 / 96) true)))
                  (Tree.witness (17 / 192) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (5 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.witness (-77 / 192) true)))
          (Tree.witness (64 / 27) false)))
      (Tree.witness (-3 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 65) false)
                  (Tree.witness (-96 / 85) true)))
              (Tree.witness (7 / 96) false))
            (Tree.witness (-48 / 43) true))
          (Tree.witness (-64 / 57) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 21) false)
                  (Tree.split
                    (Tree.witness (12 / 5) false)
                    (Tree.witness (-192 / 167) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 79) false)
                    (Tree.witness (-32 / 11) false))
                  (Tree.witness (192 / 79) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-192 / 163) true)))
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-96 / 31) false)))))
            (Tree.witness (-32 / 11) false))
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (12 / 5) false)
                    (Tree.split
                      (Tree.witness (192 / 79) false)
                      (Tree.witness (1 / 12) false)))
                  (Tree.witness (-192 / 157) true))))
            (Tree.witness (-192 / 167) true))))
      (Tree.split
        (Tree.witness (5 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.witness (-192 / 61) false))
          (Tree.witness (7 / 96) false)))))

private theorem cover2RLLLLRRLRRLLR : Exterior false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover2RLLLLRRLRRLLRTree (by decide +kernel)


private theorem cover2RLLLLRRLRRLL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLRRLRRLLL) (hr.symm ▸ cover2RLLLLRRLRRLLR)

private def cover2RLLLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (-32 / 11) false))
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-3) false)))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-192 / 59) false))))
        (Tree.witness (-41 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (12 / 5) false)
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 79) false)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-96 / 31) false))
            (Tree.split
              (Tree.witness (192 / 79) false)
              (Tree.split
                (Tree.witness (12 / 5) false)
                (Tree.split
                  (Tree.witness (-192 / 61) false)
                  (Tree.witness (96 / 41) false)))))
          (Tree.witness (16 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (-96 / 29) false))
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 29) false)
                  (Tree.split
                    (Tree.witness (-192 / 59) false)
                    (Tree.witness (64 / 29) false)))
                (Tree.witness (-77 / 192) true))))
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.witness (192 / 85) false)
                (Tree.witness (-7 / 16) true))))))))

private theorem cover2RLLLLRRLRRLR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLLLLRRLRRLRTree (by decide +kernel)


private theorem cover2RLLLLRRLRRL : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLRRLRRLL) (hr.symm ▸ cover2RLLLLRRLRRLR)

private def cover2RLLLLRRLRRRTree : Tree :=
  (Tree.witness (-37 / 96) true)

private theorem cover2RLLLLRRLRRR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 3 cover2RLLLLRRLRRRTree (by decide +kernel)


private theorem cover2RLLLLRRLRR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLRRLRRL) (hr.symm ▸ cover2RLLLLRRLRRR)


private theorem cover2RLLLLRRLR : Exterior false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLRRLRL) (hr.symm ▸ cover2RLLLLRRLRR)


private theorem cover2RLLLLRRL : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLRRLL) (hr.symm ▸ cover2RLLLLRRLR)

private def cover2RLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-47 / 96) true)
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (192 / 89) false))
          (Tree.witness (-35 / 64) true))
        (Tree.witness (-95 / 192) true))))

private theorem cover2RLLLLRRR : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover2RLLLLRRRTree (by decide +kernel)


private theorem cover2RLLLLRR : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLRRL) (hr.symm ▸ cover2RLLLLRRR)


private theorem cover2RLLLLR : Exterior false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLRL) (hr.symm ▸ cover2RLLLLRR)


private theorem cover2RLLLL : Exterior false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLL) (hr.symm ▸ cover2RLLLLR)

private def cover2RLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.witness (64 / 27) false))

private theorem cover2RLLLRLL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 cover2RLLLRLLTree (by decide +kernel)

private def cover2RLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (-192 / 155) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (2169851 / 800000) false)))
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (96 / 37) false))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.witness (-192 / 145) true)
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-48 / 35) true))))

private theorem cover2RLLLRLRL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RLLLRLRLTree (by decide +kernel)

private def cover2RLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (32 / 13) false))
                (Tree.witness (17 / 64) false)))
            (Tree.witness (64 / 27) false))
          (Tree.witness (192 / 77) false))
        (Tree.witness (55 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.split
            (Tree.witness (-16 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (-64 / 43) true)))
              (Tree.witness (-31901933 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (43 / 192) false)))
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.witness (-89 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.witness (-48 / 29) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 89) false)
                (Tree.witness (23 / 96) false))
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (25 / 96) false)))))))
    (Tree.split
      (Tree.witness (192 / 85) false)
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (43 / 192) false))
              (Tree.witness (-31 / 64) true))
            (Tree.witness (-23 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 29) false)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (23 / 96) false)
                      (Tree.witness (-31 / 64) true))
                    (Tree.witness (-91 / 192) true)))))
            (Tree.split
              (Tree.witness (16 / 7) false)
              (Tree.witness (-31 / 64) true)))))))

private theorem cover2RLLLRLRRL : Exterior false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RLLLRLRRLTree (by decide +kernel)

private def cover2RLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 27) false)
      (Tree.split
        (Tree.witness (-96 / 67) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 39) true)
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.witness (-96 / 59) true)))
          (Tree.witness (-64 / 39) true))))
    (Tree.split
      (Tree.witness (192 / 77) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 25) false)
              (Tree.witness (-83 / 192) true))
            (Tree.witness (64 / 27) false))
          (Tree.witness (32 / 13) false))
        (Tree.witness (192 / 91) false))))

private theorem cover2RLLLRLRRR : Exterior false true (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RLLLRLRRRTree (by decide +kernel)


private theorem cover2RLLLRLRR : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLLRLRRL) (hr.symm ▸ cover2RLLLRLRRR)


private theorem cover2RLLLRLR : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLRLRL) (hr.symm ▸ cover2RLLLRLRR)


private theorem cover2RLLLRL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLLRLL) (hr.symm ▸ cover2RLLLRLR)

private def cover2RLLLRRLTree : Tree :=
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
                (Tree.witness (-64 / 57) true))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (192 / 73) false))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (12 / 5) false))

private theorem cover2RLLLRRL : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 cover2RLLLRRLTree (by decide +kernel)

private def cover2RLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (192 / 73) false))
          (Tree.witness (48 / 19) false))
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.witness (64 / 25) false))
                (Tree.witness (3 / 64) false))
              (Tree.witness (-192 / 157) true))
            (Tree.witness (-64 / 53) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.split
                (Tree.witness (12 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (12 / 5) false)
                        (Tree.witness (-77 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 41) true)
                          (Tree.witness (192 / 83) false))
                        (Tree.witness (1 / 16) false)))
                    (Tree.split
                      (Tree.witness (64 / 27) false)
                      (Tree.witness (-6 / 5) true)))
                  (Tree.witness (96 / 43) false))))
            (Tree.witness (64 / 27) false)))
        (Tree.split
          (Tree.witness (1 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 48) false)
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.split
                      (Tree.witness (-7 / 16) true)
                      (Tree.split
                        (Tree.witness (24 / 11) false)
                        (Tree.witness (-43 / 96) true)))))
                (Tree.witness (-43 / 96) true)))
            (Tree.witness (1 / 24) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.witness (-96 / 71) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 55) true)
          (Tree.witness (64 / 25) false))
        (Tree.witness (1 / 32) false))))

private theorem cover2RLLLRRRL : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RLLLRRRLTree (by decide +kernel)

private def cover2RLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 41) false)
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (192 / 89) false))))
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-89 / 192) true))))
          (Tree.witness (96 / 47) false))))
    (Tree.witness (24 / 11) false))

private theorem cover2RLLLRRRR : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover2RLLLRRRRTree (by decide +kernel)


private theorem cover2RLLLRRR : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLRRRL) (hr.symm ▸ cover2RLLLRRRR)


private theorem cover2RLLLRR : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLLRRL) (hr.symm ▸ cover2RLLLRRR)


private theorem cover2RLLLR : Exterior false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLLRL) (hr.symm ▸ cover2RLLLRR)


private theorem cover2RLLL : Exterior false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLLL) (hr.symm ▸ cover2RLLLR)

private def cover2RLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (9 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.witness (-55 / 96) true))
          (Tree.witness (53 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (43 / 192) false)))
              (Tree.witness (-37 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (19 / 96) false)))
              (Tree.witness (-113 / 192) true)))
          (Tree.witness (23 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (65 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.split
                      (Tree.witness (17 / 64) false)
                      (Tree.split
                        (Tree.witness (1 / 4) false)
                        (Tree.split
                          (Tree.witness (-192 / 115) true)
                          (Tree.witness (7 / 32) false)))))
                  (Tree.witness (5 / 24) false)))
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (47 / 192) false)
                      (Tree.witness (192 / 95) false))
                    (Tree.witness (192 / 95) false))
                  (Tree.witness (5 / 24) false)))))
          (Tree.witness (19 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (24 / 11) false))
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (-41 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 25) false)
                (Tree.split
                  (Tree.witness (192 / 101) false)
                  (Tree.witness (5 / 24) false)))
              (Tree.witness (32 / 17) false))
            (Tree.witness (192 / 101) false))
          (Tree.split
            (Tree.witness (23 / 96) false)
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (96 / 55) false)))))))

private theorem cover2RLLR : Exterior false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover2RLLRTree (by decide +kernel)


private theorem cover2RLL : Exterior false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2RLLL) (hr.symm ▸ cover2RLLR)

private def cover2RLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-64 / 39) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.witness (-192 / 115) true)))
                (Tree.witness (-47 / 96) true)))))
        (Tree.witness (-89 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 64) false)
          (Tree.witness (-29 / 64) true))
        (Tree.witness (-1 / 2) true))))

private theorem cover2RLRL : Exterior false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover2RLRLTree (by decide +kernel)

private def cover2RLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.witness (-13 / 24) true))
            (Tree.witness (-97 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.witness (-17 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (11 / 64) false))
              (Tree.witness (-37 / 64) true))))
        (Tree.witness (19 / 96) false))
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-59 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.witness (-21 / 32) true)))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.witness (-131 / 192) true))))
      (Tree.witness (-5 / 8) true)))

private theorem cover2RLRRL : Exterior false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover2RLRRLTree (by decide +kernel)

private def cover2RLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-17 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.witness (-192 / 109) true))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-95 / 192) true))))
        (Tree.witness (3 / 16) false))
      (Tree.split
        (Tree.witness (-101 / 192) true)
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.split
            (Tree.witness (-96 / 49) true)
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-109 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (3 / 16) false))
              (Tree.witness (-103 / 192) true))
            (Tree.witness (-33 / 64) true)))
        (Tree.witness (11 / 64) false))
      (Tree.witness (-35 / 64) true)))

private theorem cover2RLRRRLLLL : Exterior false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RLRRRLLLLTree (by decide +kernel)

private def cover2RLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 19) true)
                (Tree.witness (5 / 24) false))
              (Tree.witness (-192 / 109) true)))
          (Tree.witness (-64 / 37) true))
        (Tree.witness (7 / 32) false))
      (Tree.witness (-96 / 49) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-192 / 109) true))
                (Tree.witness (13 / 64) false))
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.witness (7 / 32) false))
              (Tree.witness (-13 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 113) true)
                (Tree.witness (25 / 96) false))
              (Tree.witness (-192 / 109) true))
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (-47 / 96) true))))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (12 / 7) false)))
                (Tree.witness (31 / 192) false))))))
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (11 / 64) false))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-9 / 16) true))
          (Tree.split
            (Tree.witness (-96 / 49) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (3 / 16) false))
              (Tree.witness (-113 / 192) true)))))))

private theorem cover2RLRRRLLLR : Exterior false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RLRRRLLLRTree (by decide +kernel)


private theorem cover2RLRRRLLL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRRLLLL) (hr.symm ▸ cover2RLRRRLLLR)

private def cover2RLRRRLLRTree : Tree :=
  (Tree.witness (19 / 96) false)

private theorem cover2RLRRRLLR : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RLRRRLLRTree (by decide +kernel)


private theorem cover2RLRRRLL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RLRRRLLL) (hr.symm ▸ cover2RLRRRLLR)

private def cover2RLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-55 / 96) true)
      (Tree.witness (-24 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.witness (-258869541 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.witness (-258869541 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (-258869541 / 100000000) true))
            (Tree.witness (31 / 192) false))
          (Tree.witness (-39 / 64) true)))))

private theorem cover2RLRRRLR : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 3 cover2RLRRRLRTree (by decide +kernel)


private theorem cover2RLRRRL : Exterior false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLRRRLL) (hr.symm ▸ cover2RLRRRLR)

private def cover2RLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.witness (-35 / 64) true))
                  (Tree.witness (64 / 33) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (64 / 37) false))
                (Tree.witness (192 / 115) false)))
            (Tree.witness (-109 / 192) true))
          (Tree.split
            (Tree.witness (192 / 107) false)
            (Tree.witness (-29 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-65 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-41 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-19 / 32) true))
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-21 / 32) true))))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-47 / 64) true))))))))
    (Tree.witness (-19 / 32) true))

private theorem cover2RLRRRR : Exterior false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 cover2RLRRRRTree (by decide +kernel)


private theorem cover2RLRRR : Exterior false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RLRRRL) (hr.symm ▸ cover2RLRRRR)


private theorem cover2RLRR : Exterior false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RLRRL) (hr.symm ▸ cover2RLRRR)


private theorem cover2RLR : Exterior false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2RLRL) (hr.symm ▸ cover2RLRR)


private theorem cover2RL : Exterior false true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLL) (hr.symm ▸ cover2RLR)

public theorem cover2RL_checked : Exterior false true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover2RL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.witness (5 / 32) false))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (2169851 / 800000) false))
                      (Tree.witness (7642543 / 50000000) false))))))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-64) true))))))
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
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false))))))
    (Tree.split
      (Tree.witness (-64) true)
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-25000000 / 319601) true))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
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
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-64) true))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-64) true))
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false)))))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (185 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (185 / 256)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRLTree : Tree :=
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
                  (Tree.witness (-64) true)
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-64) true)))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.witness (-64) true))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (96 / 35) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-64) true))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))))))))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.witness (-258869541 / 100000000) false)
        (Tree.witness (-64) true))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (96 / 35) false))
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
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 25) false)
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
              (Tree.witness (96 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) false)
                  (Tree.witness (96 / 35) false))
                (Tree.witness (96 / 35) false)))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-258869541 / 100000000) false))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (96 / 35) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRR : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) 0 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) 0 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (93 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (185 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (93 / 128)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (185 / 256), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (93 / 128)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (2169851 / 800000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-25000000 / 319601) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (96 / 35) false)
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.witness (96 / 35) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-64) true))
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (7642543 / 50000000) false))))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-25000000 / 319601) true)))
                (Tree.witness (-64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (2169851 / 800000) false))
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-64) true)))))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-25000000 / 319601) true)))
                (Tree.witness (2169851 / 800000) false)))))))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 35) false)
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
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (7642543 / 50000000) false))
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
                  (Tree.witness (96 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRLTree : Tree :=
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
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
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
                        (Tree.witness (96 / 35) false)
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
            (Tree.witness (2169851 / 800000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (93 / 128), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (93 / 128), (47 / 64)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-64) true)))
          (Tree.witness (-25000000 / 319601) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (7642543 / 50000000) false))))))
      (Tree.split
        (Tree.witness (-64) true)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))))))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-64) true))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-25000000 / 319601) true))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (7642543 / 50000000) false))))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-25000000 / 319601) true)))))
          (Tree.witness (-25000000 / 319601) true)))
      (Tree.witness (-64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-258869541 / 100000000) false)))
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
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-25000000 / 319601) true))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false))))))
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLR : Exterior false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLL : Exterior false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 = (⟨(63 / 256), (127 / 512), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRLTree : Tree :=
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

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRL : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRRTree : Tree :=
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
                  (Tree.witness (-64) true))
                (Tree.witness (2169851 / 800000) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (96 / 35) false))
            (Tree.witness (7642543 / 50000000) false))))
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
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.witness (-258869541 / 100000000) false)))
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.witness (2169851 / 800000) false)))))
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
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-258869541 / 100000000) false)))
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
                  (Tree.witness (-258869541 / 100000000) false))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-25000000 / 319601) true)
                        (Tree.witness (2169851 / 800000) false)))
                    (Tree.witness (7642543 / 50000000) false))
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-258869541 / 100000000) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (7642543 / 50000000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRR : Exterior false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) :=
  check_sound false false (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLR : Exterior false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by
  have hl : left (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-137 / 512), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 = (⟨(127 / 512), (1 / 4), (-137 / 512), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 0 = (⟨(63 / 256), (127 / 512), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 0 = (⟨(127 / 512), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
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
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.witness (2169851 / 800000) false)
                      (Tree.witness (-64) true)))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.witness (-25000000 / 319601) true))))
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
                      (Tree.split
                        (Tree.witness (2169851 / 800000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-64) true)
                            (Tree.witness (2169851 / 800000) false))
                          (Tree.witness (2169851 / 800000) false)))
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (187 / 256), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (187 / 256), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (187 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 3 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (187 / 256), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-203 / 256), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 2 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-203 / 256), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (93 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (93 / 128), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRLR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL_checked : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL
private def cover3RLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (-31901933 / 100000000) true)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-192 / 65) false))))
          (Tree.witness (-31901933 / 100000000) true)))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 67) false)
                  (Tree.witness (13 / 192) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-6 / 5) true))))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRR : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 3 cover3RLLRLRRTree (by decide +kernel)

public theorem cover3RLLRLRR_checked : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := cover3RLLRLRR
private def cover3RRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-161 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-89 / 96) true))
            (Tree.witness (-179 / 192) true))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (-31 / 32) true))))
            (Tree.witness (-47 / 48) true))
          (Tree.witness (-1) true))))
    (Tree.witness (-57 / 64) true))

private theorem cover3RRLL : Exterior false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 cover3RRLLTree (by decide +kernel)

private def cover3RRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-258869541 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (-64 / 63) true)))
                (Tree.witness (23 / 192) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-258869541 / 100000000) false)))
                      (Tree.witness (-258869541 / 100000000) false))
                    (Tree.witness (-96 / 95) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.witness (-31901933 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.witness (7642543 / 50000000) false))))
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-48 / 17) false)))))
              (Tree.witness (-192 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 23) true)
                  (Tree.witness (-192 / 67) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 64) false)
                      (Tree.witness (-32 / 11) false))
                    (Tree.witness (1 / 24) false))))
              (Tree.witness (-192 / 173) true)))))
      (Tree.witness (-8 / 7) true))
    (Tree.witness (-192 / 167) true))

private theorem cover3RRLR : Exterior false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover3RRLRTree (by decide +kernel)


private theorem cover3RRL : Exterior false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3RRLL) (hr.symm ▸ cover3RRLR)

private def cover3RRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (192 / 157) false))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (192 / 155) false)))))
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.witness (192 / 169) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-155 / 192) true)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (192 / 163) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (4 / 3) false)
          (Tree.split
            (Tree.witness (6 / 5) false)
            (Tree.witness (-181 / 192) true)))
        (Tree.witness (32 / 27) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (-187 / 192) true))))
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-59 / 64) true))
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-181 / 192) true)))))
      (Tree.split
        (Tree.witness (-173 / 192) true)
        (Tree.witness (-57 / 64) true))))

private theorem cover3RRRL : Exterior false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover3RRRLTree (by decide +kernel)

private def cover3RRRRLLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (5 / 48) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.witness (-192 / 175) true))
                        (Tree.witness (1 / 12) false)))
                    (Tree.witness (5 / 64) false)))
                (Tree.witness (7642543 / 50000000) false)))
            (Tree.witness (3 / 32) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-64 / 23) false)
                    (Tree.witness (-31901933 / 100000000) true)))
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.split
                    (Tree.witness (-64 / 57) true)
                    (Tree.witness (7 / 192) false))))
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (-96 / 31) false))))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (5 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.witness (59 / 64) false))
        (Tree.witness (7 / 192) false))
      (Tree.witness (1 / 64) false)))

private theorem cover3RRRRLL : Exterior false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 2 cover3RRRRLLTree (by decide +kernel)

private def cover3RRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 24) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.witness (89 / 96) false))
                (Tree.witness (-192 / 173) true))
              (Tree.witness (-96 / 91) true)))
          (Tree.witness (89 / 96) false))
        (Tree.split
          (Tree.witness (-16 / 15) true)
          (Tree.witness (85 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (17 / 192) false))
        (Tree.witness (-192 / 185) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 83) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.witness (-64 / 57) true)))
                    (Tree.witness (-31901933 / 100000000) true)))
                (Tree.witness (-96 / 79) true))
              (Tree.witness (-192 / 167) true))
            (Tree.witness (-192 / 65) false))
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.split
                  (Tree.witness (-6 / 5) true)
                  (Tree.witness (1 / 24) false))))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 59) false)
                  (Tree.witness (-31901933 / 100000000) true))))))
        (Tree.split
          (Tree.witness (-96 / 79) true)
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 85) true)
                  (Tree.witness (155 / 192) false))
                (Tree.witness (161 / 192) false)))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 53) true)
                  (Tree.witness (83 / 96) false))
                (Tree.witness (-24 / 19) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 169) true)
          (Tree.witness (1 / 32) false))
        (Tree.witness (-192 / 161) true))))

private theorem cover3RRRRLRL : Exterior false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 3 cover3RRRRLRLTree (by decide +kernel)

private def cover3RRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (175 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.witness (-27 / 64) true))
          (Tree.witness (149 / 192) false))
        (Tree.witness (149 / 192) false))
      (Tree.split
        (Tree.witness (0) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (0) false)
                (Tree.witness (77 / 96) false))
              (Tree.witness (-1 / 192) false)))
          (Tree.witness (1 / 48) false)))))

private theorem cover3RRRRLRR : Exterior false false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 3 cover3RRRRLRRTree (by decide +kernel)


private theorem cover3RRRRLR : Exterior false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RRRRLRL) (hr.symm ▸ cover3RRRRLRR)


private theorem cover3RRRRL : Exterior false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RRRRLL) (hr.symm ▸ cover3RRRRLR)

private def cover3RRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 16) false)
    (Tree.split
      (Tree.witness (-192 / 167) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.witness (-1 / 192) false))))

private theorem cover3RRRRR : Exterior false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover3RRRRRTree (by decide +kernel)


private theorem cover3RRRR : Exterior false false (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3RRRRL) (hr.symm ▸ cover3RRRRR)


private theorem cover3RRR : Exterior false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3RRRL) (hr.symm ▸ cover3RRRR)


private theorem cover3RR : Exterior false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover3RRL) (hr.symm ▸ cover3RRR)

public theorem cover3RR_checked : Exterior false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3RR

end CFM.Five.PhaseCover
