module

public import MathResearch.CFM5.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

private def cover0LLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.witness (65 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (107 / 192) false))
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-1 / 2) true))))
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (17 / 24) false))
              (Tree.witness (-31 / 64) true))
            (Tree.witness (-17 / 32) true))))
      (Tree.witness (-15 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 167) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-107 / 192) true)
                          (Tree.witness (15 / 32) false))
                        (Tree.witness (-107 / 192) true))
                      (Tree.witness (-107 / 192) true))
                    (Tree.witness (-192 / 169) false)))
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-16 / 13) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-6 / 5) false)
                (Tree.witness (3 / 2) false))
              (Tree.witness (-13 / 24) true)))
          (Tree.witness (-19 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) true)
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-7 / 12) true)))
          (Tree.witness (-19 / 32) true))
        (Tree.witness (-59 / 96) true))))

private theorem cover0LLL : Exterior true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 cover0LLLTree (by decide +kernel)

private def cover0LLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 31) false)
            (Tree.witness (37 / 64) false))
          (Tree.witness (53 / 96) false))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (192 / 83) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (113 / 192) false)
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (96 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (39 / 64) false)
                  (Tree.witness (-109 / 192) true))
                (Tree.witness (64 / 27) false)))
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (107 / 192) false)))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (12 / 5) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (107 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (7 / 16) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.witness (59 / 96) false))
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.witness (-103 / 192) true)))))
          (Tree.witness (-47 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-25000000 / 319601) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 96) false)
              (Tree.split
                (Tree.witness (13 / 24) false)
                (Tree.witness (192) true)))
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (-109 / 192) true)))))))))

private theorem cover0LLRL : Exterior true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover0LLRLTree (by decide +kernel)

private def cover0LLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.witness (91 / 192) false)))
                (Tree.witness (31 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 61) true)
                    (Tree.witness (83 / 192) false))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (43 / 96) false)
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-115 / 192) true))
                      (Tree.witness (-192 / 55) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (79 / 192) false))
                  (Tree.witness (-59 / 96) true))))
            (Tree.witness (43 / 96) false)))
        (Tree.split
          (Tree.witness (83 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-39 / 64) true))
            (Tree.witness (27 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 21) true)
            (Tree.witness (19 / 48) false))
          (Tree.split
            (Tree.witness (-24 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (77 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 53) true)
                    (Tree.witness (19 / 48) false)))
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.split
                    (Tree.witness (-48 / 11) true)
                    (Tree.witness (71 / 192) false))))
              (Tree.witness (-64 / 17) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 12) false)
              (Tree.witness (-96 / 29) true))
            (Tree.witness (67 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.witness (-48 / 11) true)
                (Tree.witness (17 / 48) false)))))))
    (Tree.witness (5 / 12) false))

private theorem cover0LLRRLL : Exterior true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 2 cover0LLRRLLTree (by decide +kernel)

private def cover0LLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 15) false)
                    (Tree.split
                      (Tree.witness (48 / 25) false)
                      (Tree.split
                        (Tree.witness (7 / 16) false)
                        (Tree.witness (-31 / 48) true))))
                  (Tree.witness (43 / 96) false))
                (Tree.witness (2) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (79 / 192) false))
                (Tree.witness (-29 / 48) true)))))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (32 / 17) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (89 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 12) false)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-41 / 64) true))))
        (Tree.witness (-119 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 23) true)
                  (Tree.split
                    (Tree.witness (64 / 33) false)
                    (Tree.witness (-96 / 23) true)))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (192 / 103) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-4) true))
                  (Tree.split
                    (Tree.witness (13 / 32) false)
                    (Tree.split
                      (Tree.witness (-192 / 41) true)
                      (Tree.witness (19 / 48) false))))
                (Tree.witness (-127 / 192) true)))
            (Tree.witness (-96 / 19) true)))
        (Tree.witness (-133 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (3 / 8) false))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-131 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.split
                    (Tree.witness (37 / 96) false)
                    (Tree.witness (-64 / 15) true)))
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-17 / 24) true))))
        (Tree.witness (-47 / 64) true))))

private theorem cover0LLRRLRL : Exterior true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 3 cover0LLRRLRLTree (by decide +kernel)

private def cover0LLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 15) false)
      (Tree.split
        (Tree.witness (83 / 192) false)
        (Tree.witness (64 / 33) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2) false)
              (Tree.split
                (Tree.witness (3 / 8) false)
                (Tree.witness (64 / 33) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 11) true)
                  (Tree.witness (32 / 17) false))
                (Tree.witness (192 / 107) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 8) false)
                    (Tree.witness (-48 / 11) true))
                  (Tree.witness (11 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 55) false)
                    (Tree.witness (-192 / 37) true))
                  (Tree.witness (24 / 13) false)))))
          (Tree.witness (32 / 17) false))
        (Tree.witness (192 / 109) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (35 / 96) false)
                        (Tree.witness (-23 / 32) true))
                      (Tree.witness (-45 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (73 / 192) false)
                        (Tree.witness (-35 / 48) true))
                      (Tree.witness (-17 / 24) true)))
                  (Tree.witness (23 / 64) false)))
              (Tree.witness (23 / 64) false)))
          (Tree.witness (67 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-17 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.witness (16 / 9) false))
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-3 / 4) true)))
          (Tree.witness (96 / 55) false)))))

private theorem cover0LLRRLRR : Exterior true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 3 cover0LLRRLRRTree (by decide +kernel)


private theorem cover0LLRRLR : Exterior true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LLRRLRL) (hr.symm ▸ cover0LLRRLRR)


private theorem cover0LLRRL : Exterior true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LLRRLL) (hr.symm ▸ cover0LLRRLR)

private def cover0LLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (83 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (11 / 32) false)))
          (Tree.witness (-131 / 192) true)))
      (Tree.witness (35 / 96) false))
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.witness (85 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-133 / 192) true)))))

private theorem cover0LLRRR : Exterior true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover0LLRRRTree (by decide +kernel)


private theorem cover0LLRR : Exterior true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LLRRL) (hr.symm ▸ cover0LLRRR)


private theorem cover0LLR : Exterior true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0LLRL) (hr.symm ▸ cover0LLRR)


private theorem cover0LL : Exterior true true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover0LLL) (hr.symm ▸ cover0LLR)

private def cover0LRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (77 / 96) false)
            (Tree.witness (-47 / 96) true))
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (2 / 3) false)
                    (Tree.witness (-7 / 12) true))
                  (Tree.split
                    (Tree.witness (59 / 96) false)
                    (Tree.witness (-7 / 12) true))))
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (121 / 192) false))))))
        (Tree.witness (155 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.split
            (Tree.witness (17 / 24) false)
            (Tree.witness (-29 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 64) false)
            (Tree.witness (-47 / 96) true))
          (Tree.witness (125 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.witness (96 / 65) false))
          (Tree.witness (-61 / 96) true))
        (Tree.split
          (Tree.witness (63 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (149 / 192) false)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) true)
                    (Tree.witness (-41 / 64) true))))
              (Tree.witness (-113 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.split
                  (Tree.witness (51 / 64) false)
                  (Tree.witness (-67 / 96) true)))
              (Tree.witness (-65 / 96) true)))))
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (15 / 16) false)
              (Tree.witness (-45 / 64) true)))
          (Tree.witness (-41 / 64) true)))))

private theorem cover0LRL : Exterior true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 3 cover0LRLTree (by decide +kernel)

private def cover0LRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192) true)
            (Tree.witness (31 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.split
                          (Tree.witness (7 / 12) false)
                          (Tree.witness (-31 / 48) true))))
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (96) true))
              (Tree.split
                (Tree.witness (119 / 192) false)
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 7) true)
                      (Tree.witness (35 / 64) false))
                    (Tree.witness (13 / 24) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (9 / 16) false))
              (Tree.witness (109 / 192) false))))
        (Tree.witness (64) true))
      (Tree.split
        (Tree.witness (19 / 32) false)
        (Tree.split
          (Tree.witness (-192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.witness (53 / 96) false))
            (Tree.witness (109 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.witness (61 / 96) false)))
                  (Tree.witness (55 / 96) false)))
              (Tree.witness (19 / 32) false)))
          (Tree.witness (107 / 192) false))
        (Tree.split
          (Tree.witness (192 / 5) true)
          (Tree.split
            (Tree.witness (192 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (103 / 192) false)
                (Tree.witness (16) true))
              (Tree.split
                (Tree.witness (33 / 64) false)
                (Tree.witness (64 / 5) true))))))
      (Tree.split
        (Tree.witness (109 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 64) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (107 / 192) false)))
          (Tree.witness (17 / 32) false)))))

private theorem cover0LRRL : Exterior true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover0LRRLTree (by decide +kernel)

private def cover0LRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (-17 / 24) true)))
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 17) false)
                  (Tree.witness (25 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (64 / 33) false))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.split
                      (Tree.witness (17 / 32) false)
                      (Tree.witness (-11 / 16) true)))))
              (Tree.witness (-71 / 96) true))))
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (35 / 64) false))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-37 / 48) true)))))
      (Tree.witness (-73 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 53) false)
        (Tree.split
          (Tree.witness (192 / 107) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.witness (-137 / 192) true))
            (Tree.witness (96 / 53) false))))
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.witness (64 / 37) false))
          (Tree.witness (-49 / 64) true)))))

private theorem cover0LRRRLL : Exterior true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 2 cover0LRRRLLTree (by decide +kernel)

private def cover0LRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) true)
              (Tree.witness (-139 / 192) true))
            (Tree.witness (5 / 48) true))
          (Tree.witness (7642543 / 50000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.witness (33 / 64) false)
              (Tree.witness (-3 / 4) true)))
          (Tree.split
            (Tree.witness (29 / 48) false)
            (Tree.witness (3 / 32) true))))
      (Tree.witness (-145 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) true)
                    (Tree.witness (96 / 7) true))
                  (Tree.witness (1 / 12) true)))
              (Tree.witness (1 / 16) true))
            (Tree.witness (64 / 35) false))
          (Tree.witness (7 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.witness (64 / 37) false))
                  (Tree.witness (5 / 96) true))
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.witness (91 / 192) false))))
            (Tree.split
              (Tree.witness (64 / 5) true)
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.split
                  (Tree.witness (64 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (85 / 192) false)
                      (Tree.witness (-73 / 96) true))
                    (Tree.witness (192 / 25) true))))))
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.split
              (Tree.witness (15 / 32) false)
              (Tree.witness (5 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.witness (1 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.witness (64 / 43) false))
          (Tree.witness (5 / 192) true)))))

private theorem cover0LRRRLR : Exterior true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 2 cover0LRRRLRTree (by decide +kernel)


private theorem cover0LRRRL : Exterior true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LRRRLL) (hr.symm ▸ cover0LRRRLR)

private def cover0LRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (192 / 109) false))
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.witness (-143 / 192) true))))
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-149 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.witness (17 / 32) false))
          (Tree.witness (-73 / 96) true))
        (Tree.witness (-157 / 192) true))
      (Tree.split
        (Tree.witness (11 / 24) false)
        (Tree.witness (-157 / 192) true))))

private theorem cover0LRRRR : Exterior true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover0LRRRRTree (by decide +kernel)


private theorem cover0LRRR : Exterior true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LRRRL) (hr.symm ▸ cover0LRRRR)


private theorem cover0LRR : Exterior true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRL) (hr.symm ▸ cover0LRRR)


private theorem cover0LR : Exterior true true (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRL) (hr.symm ▸ cover0LRR)


private theorem cover0L : Exterior true true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover0LL) (hr.symm ▸ cover0LR)

public theorem cover0L_checked : Exterior true true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover0L
private def cover3LLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 32) true)
    (Tree.witness (-9 / 64) true))

private theorem cover3LLLLLL : Exterior false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 cover3LLLLLLTree (by decide +kernel)

private def cover3LLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) true)
              (Tree.witness (192 / 109) false))
            (Tree.split
              (Tree.witness (-19 / 192) true)
              (Tree.witness (192 / 121) false))))
        (Tree.witness (32 / 19) false))
      (Tree.witness (96 / 55) false))
    (Tree.split
      (Tree.witness (29 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 55) false)
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (9 / 32) false)
                      (Tree.witness (96 / 61) false))
                    (Tree.witness (7 / 24) false)))
                (Tree.witness (55 / 192) false))
              (Tree.witness (192 / 125) false))))
        (Tree.witness (48 / 29) false))))

private theorem cover3LLLLLRLL : Exterior false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLLLLRLLTree (by decide +kernel)

private def cover3LLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 17) true)
      (Tree.witness (-25 / 192) true))
    (Tree.split
      (Tree.witness (-32 / 3) true)
      (Tree.split
        (Tree.witness (192 / 121) false)
        (Tree.witness (-96 / 11) true))))

private theorem cover3LLLLLRLRL : Exterior false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover3LLLLLRLRLTree (by decide +kernel)

private def cover3LLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 32) true)
        (Tree.witness (-7 / 48) true))
      (Tree.witness (-7 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 29) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-32 / 5) true)))
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.witness (192 / 137) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 25) true)
                  (Tree.split
                    (Tree.witness (53 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 23) true)
                      (Tree.split
                        (Tree.witness (55 / 192) false)
                        (Tree.witness (-96 / 13) true)))))
                (Tree.witness (-192 / 29) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 192) true)
                    (Tree.witness (96 / 65) false))
                  (Tree.witness (53 / 192) false))
                (Tree.witness (-192 / 23) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.witness (64 / 43) false))
                    (Tree.witness (3 / 2) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 6) true)
                      (Tree.split
                        (Tree.witness (3 / 2) false)
                        (Tree.witness (-64 / 7) true)))
                    (Tree.witness (-167 / 192) true)))
                (Tree.witness (-192 / 23) true))
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.split
                  (Tree.witness (-48 / 5) true)
                  (Tree.split
                    (Tree.witness (-32 / 3) true)
                    (Tree.split
                      (Tree.witness (-64 / 35) false)
                      (Tree.witness (96 / 71) false))))))))
        (Tree.witness (-8) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 32) true)
            (Tree.witness (64 / 41) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (-13 / 96) true))
              (Tree.witness (-13 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 2) false)
                        (Tree.witness (-48 / 5) true))
                      (Tree.witness (192 / 131) false))
                    (Tree.witness (192 / 131) false))))
              (Tree.witness (192 / 125) false))))
        (Tree.split
          (Tree.witness (-12) true)
          (Tree.split
            (Tree.witness (-31 / 192) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.witness (-13 / 96) true)))))))

private theorem cover3LLLLLRLRR : Exterior false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover3LLLLLRLRRTree (by decide +kernel)


private theorem cover3LLLLLRLR : Exterior false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLLLRLRL) (hr.symm ▸ cover3LLLLLRLRR)


private theorem cover3LLLLLRL : Exterior false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLLLLRLL) (hr.symm ▸ cover3LLLLLRLR)

private def cover3LLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 121) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 55) false)
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.witness (-7 / 48) true)))
          (Tree.witness (8 / 5) false)))
      (Tree.split
        (Tree.witness (-35 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.witness (-31 / 192) true))
          (Tree.witness (192 / 137) false)))))

private theorem cover3LLLLLRR : Exterior false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 cover3LLLLLRRTree (by decide +kernel)


private theorem cover3LLLLLR : Exterior false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLLLLRL) (hr.symm ▸ cover3LLLLLRR)


private theorem cover3LLLLL : Exterior false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLLL) (hr.symm ▸ cover3LLLLLR)

private def cover3LLLLRLTree : Tree :=
  (Tree.witness (23 / 96) false)

private theorem cover3LLLLRL : Exterior false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 2 cover3LLLLRLTree (by decide +kernel)

private def cover3LLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.split
                  (Tree.witness (19 / 64) false)
                  (Tree.split
                    (Tree.witness (64 / 41) false)
                    (Tree.witness (-53 / 64) true)))))
            (Tree.witness (53 / 192) false)))
        (Tree.witness (55 / 192) false)))
    (Tree.witness (17 / 64) false))

private theorem cover3LLLLRRLL : Exterior false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLLLRRLLTree (by decide +kernel)

private def cover3LLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (47 / 192) false)
      (Tree.split
        (Tree.witness (-5 / 32) true)
        (Tree.split
          (Tree.witness (-3 / 16) true)
          (Tree.split
            (Tree.witness (-96 / 11) true)
            (Tree.witness (-11 / 64) true)))))
    (Tree.split
      (Tree.witness (41 / 192) false)
      (Tree.witness (-19 / 96) true)))

private theorem cover3LLLLRRLRLL : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover3LLLLRRLRLLTree (by decide +kernel)

private def cover3LLLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 32) false)
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.witness (-192 / 109) false)))
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 8) true)
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (1 / 4) false)))
              (Tree.witness (23 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 48) true)
            (Tree.witness (-192 / 113) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (53 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (17 / 64) false)
                        (Tree.witness (-55 / 64) true))
                      (Tree.witness (-41 / 48) true)))
                  (Tree.witness (17 / 64) false))
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-53 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (49 / 192) false)
                        (Tree.witness (48 / 35) false))
                      (Tree.witness (25 / 96) false))
                    (Tree.witness (-192 / 19) true)))
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-192 / 107) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.witness (49 / 192) false))
                (Tree.witness (-173 / 192) true))))))
      (Tree.split
        (Tree.witness (47 / 192) false)
        (Tree.witness (-7 / 8) true)))
    (Tree.split
      (Tree.witness (-64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 9) false)
          (Tree.split
            (Tree.witness (15 / 64) false)
            (Tree.witness (-192 / 103) false)))
        (Tree.witness (-192 / 107) false))))

private theorem cover3LLLLRRLRLRL : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) 3 cover3LLLLRRLRLRLTree (by decide +kernel)

private def cover3LLLLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.witness (49 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 17) true)
                    (Tree.witness (1 / 4) false)))
                (Tree.witness (47 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 35) false)
                        (Tree.witness (32 / 23) false))
                      (Tree.witness (-57 / 64) true))))
                (Tree.witness (192 / 133) false)))
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (-192 / 103) false))
                (Tree.witness (49 / 192) false)))))
        (Tree.split
          (Tree.witness (1 / 4) false)
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.witness (15 / 64) false)))))
    (Tree.witness (23 / 96) false))

private theorem cover3LLLLRRLRLRRL : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover3LLLLRRLRLRRLTree (by decide +kernel)

private def cover3LLLLRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (-32 / 17) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 17) true)
                        (Tree.witness (-9 / 64) true))
                      (Tree.witness (96 / 71) false)))
                  (Tree.witness (-32 / 3) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 17) false)
                (Tree.witness (-13 / 96) true))
              (Tree.split
                (Tree.witness (-96 / 53) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 4) false)
                      (Tree.witness (-48 / 25) false))
                    (Tree.witness (-48 / 25) false))
                  (Tree.witness (-32 / 17) false)))))
          (Tree.witness (-25000000 / 319601) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-5 / 32) true))
                (Tree.witness (-31 / 192) true)))
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 4) false)
                  (Tree.split
                    (Tree.witness (-29 / 192) true)
                    (Tree.split
                      (Tree.witness (-1 / 6) true)
                      (Tree.split
                        (Tree.witness (-192 / 101) false)
                        (Tree.witness (-31 / 192) true)))))
                (Tree.witness (-29 / 192) true))))
          (Tree.witness (-1 / 6) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.witness (-17 / 96) true))
        (Tree.witness (-35 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.witness (-192 / 103) false))
            (Tree.witness (11 / 48) false))
          (Tree.witness (-192 / 101) false))
        (Tree.split
          (Tree.witness (7 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 25) false)
                (Tree.witness (-3 / 16) true)))
            (Tree.witness (7 / 32) false))))))

private theorem cover3LLLLRRLRLRRR : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) 0 cover3LLLLRRLRLRRRTree (by decide +kernel)


private theorem cover3LLLLRRLRLRR : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRLRLRRL) (hr.symm ▸ cover3LLLLRRLRLRRR)


private theorem cover3LLLLRRLRLR : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRLRLRL) (hr.symm ▸ cover3LLLLRRLRLRR)


private theorem cover3LLLLRRLRL : Exterior false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRLRLL) (hr.symm ▸ cover3LLLLRRLRLR)

private def cover3LLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-167 / 192) true)
        (Tree.split
          (Tree.witness (-24 / 13) false)
          (Tree.witness (-61 / 64) true)))
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.witness (-32 / 17) false)
              (Tree.witness (3 / 16) false)))
          (Tree.witness (17 / 96) false)))))

private theorem cover3LLLLRRLRR : Exterior false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover3LLLLRRLRRTree (by decide +kernel)


private theorem cover3LLLLRRLR : Exterior false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRLRL) (hr.symm ▸ cover3LLLLRRLRR)


private theorem cover3LLLLRRL : Exterior false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRLL) (hr.symm ▸ cover3LLLLRRLR)

private def cover3LLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (17 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.split
              (Tree.witness (-17 / 96) true)
              (Tree.witness (19 / 96) false)))
          (Tree.witness (19 / 96) false)))
      (Tree.witness (3 / 16) false)))

private theorem cover3LLLLRRR : Exterior false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 3 cover3LLLLRRRTree (by decide +kernel)


private theorem cover3LLLLRR : Exterior false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRL) (hr.symm ▸ cover3LLLLRRR)


private theorem cover3LLLLR : Exterior false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRL) (hr.symm ▸ cover3LLLLRR)


private theorem cover3LLLL : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLLLL) (hr.symm ▸ cover3LLLLR)

private def cover3LLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.witness (-13 / 48) true))
    (Tree.split
      (Tree.witness (-192 / 17) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 192) true)
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (-11 / 48) true)))
          (Tree.witness (-5 / 24) true))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (-25000000 / 319601) true))))))

private theorem cover3LLLRL : Exterior false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover3LLLRLTree (by decide +kernel)

private def cover3LLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-23 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.witness (-47 / 192) true))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-41 / 192) true)
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-25000000 / 319601) true)
                          (Tree.witness (-64 / 31) false))
                        (Tree.witness (-25000000 / 319601) true)))))
                (Tree.witness (-25000000 / 319601) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 64) true)
                    (Tree.witness (-192 / 19) true))
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.split
                      (Tree.witness (-96 / 47) false)
                      (Tree.witness (11 / 64) false))))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-12) true))))
              (Tree.witness (-7 / 32) true))
            (Tree.split
              (Tree.witness (-32 / 15) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 31) false)
                      (Tree.witness (-15 / 64) true))
                    (Tree.witness (-64 / 31) false))
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (-64 / 31) false)))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 29) false)
                      (Tree.witness (-53 / 192) true))
                    (Tree.witness (-258869541 / 100000000) false)))))))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.witness (-25000000 / 319601) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-25 / 96) true))
              (Tree.witness (-53 / 192) true))))
        (Tree.witness (-59 / 192) true))))

private theorem cover3LLLRR : Exterior false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover3LLLRRTree (by decide +kernel)


private theorem cover3LLLR : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLRL) (hr.symm ▸ cover3LLLRR)


private theorem cover3LLL : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLL) (hr.symm ▸ cover3LLLR)

private def cover3LLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 71) false)
        (Tree.witness (-25 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-192 / 67) true))
            (Tree.witness (192 / 149) false)))
        (Tree.witness (192 / 169) false)))
    (Tree.witness (16 / 13) false))

private theorem cover3LLRLL : Exterior false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover3LLRLLTree (by decide +kernel)

private def cover3LLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-48 / 17) true))
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-32 / 11) true)
                        (Tree.witness (-59 / 192) true))))
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 23) true)
                  (Tree.split
                    (Tree.witness (-192 / 65) true)
                    (Tree.witness (-79 / 192) true)))
                (Tree.split
                  (Tree.witness (-16 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (-192 / 61) true))
                    (Tree.witness (-71 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 21) true)
                    (Tree.witness (-77 / 192) true))
                  (Tree.witness (-11 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 51) false)
                      (Tree.witness (-192 / 61) true))
                    (Tree.witness (192 / 151) false))
                  (Tree.witness (-77 / 192) true)))))
          (Tree.witness (-35 / 96) true))
        (Tree.witness (-31901933 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.witness (32 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (48 / 37) false))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (24 / 19) false)))
            (Tree.witness (48 / 35) false))
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-19 / 32) true))))
        (Tree.split
          (Tree.witness (8 / 7) false)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.witness (64 / 57) false))))))

private theorem cover3LLRLR : Exterior false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover3LLRLRTree (by decide +kernel)


private theorem cover3LLRL : Exterior false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRLL) (hr.symm ▸ cover3LLRLR)

private def cover3LLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.witness (-31901933 / 100000000) true))))
    (Tree.witness (-31901933 / 100000000) true))

private theorem cover3LLRR : Exterior false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover3LLRRTree (by decide +kernel)


private theorem cover3LLR : Exterior false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLRL) (hr.symm ▸ cover3LLRR)


private theorem cover3LL : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLL) (hr.symm ▸ cover3LLR)

public theorem cover3LL_checked : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover3LL
private def cover3RLLRLRLRLLLLRRRRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-25000000 / 319601) true)))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (7642543 / 50000000) false)))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-48 / 19) false))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (45 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (45 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48) true)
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
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (-25000000 / 319601) true))))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-64) true)))))
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLLTree : Tree :=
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
                  (Tree.witness (-48) true)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (96 / 35) false))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.witness (5 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (96 / 35) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (-64) true)))
            (Tree.split
              (Tree.witness (-25000000 / 319601) true)
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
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
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64) true))
                  (Tree.witness (7642543 / 50000000) false))))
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
                    (Tree.witness (2169851 / 800000) false))))))))
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (2169851 / 800000) false))))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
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
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-25000000 / 319601) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (2169851 / 800000) false)))
                  (Tree.witness (7642543 / 50000000) false)))))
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
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (7642543 / 50000000) false)))
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64) true)
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.witness (-25000000 / 319601) true))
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
                    (Tree.witness (-48) true)
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-64) true))))
                (Tree.witness (7642543 / 50000000) false))
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.witness (-64) true))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 35) false)
                      (Tree.witness (-64 / 25) false))
                    (Tree.witness (96 / 35) false)))
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-64 / 25) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (91 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (91 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRLTree : Tree :=
  (Tree.witness (-64) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (96 / 35) false))
              (Tree.witness (96 / 35) false)))
          (Tree.witness (-64) true))
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.split
            (Tree.witness (96 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.split
                    (Tree.witness (-64) true)
                    (Tree.witness (7642543 / 50000000) false)))
                (Tree.witness (96 / 35) false))
              (Tree.witness (2169851 / 800000) false)))))
      (Tree.witness (96 / 35) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (96 / 35) false)))
            (Tree.witness (7642543 / 50000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (7642543 / 50000000) false))
              (Tree.witness (-64) true))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.witness (7642543 / 50000000) false)))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.witness (96 / 35) false))
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25000000 / 319601) true)
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (-64) true)))
              (Tree.witness (-64) true))))
        (Tree.witness (96 / 35) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRL : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) false)
            (Tree.split
              (Tree.witness (-64 / 25) false)
              (Tree.split
                (Tree.witness (-64 / 25) false)
                (Tree.witness (96 / 35) false))))
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
          (Tree.witness (2169851 / 800000) false)
          (Tree.witness (-25000000 / 319601) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) false)
              (Tree.split
                (Tree.witness (-64 / 25) false)
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (-258869541 / 100000000) false))))
            (Tree.split
              (Tree.witness (7642543 / 50000000) false)
              (Tree.split
                (Tree.witness (-64 / 25) false)
                (Tree.witness (7642543 / 50000000) false))))
          (Tree.witness (-258869541 / 100000000) false)))
      (Tree.split
        (Tree.witness (-25000000 / 319601) true)
        (Tree.split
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
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.witness (-64) true)))
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.split
                  (Tree.witness (96 / 35) false)
                  (Tree.witness (-64 / 25) false)))
              (Tree.witness (96 / 35) false)))
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-69 / 256), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 1 = (⟨(63 / 256), (1 / 4), (-69 / 256), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (91 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRLTree : Tree :=
  (Tree.witness (7642543 / 50000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (91 / 128)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (91 / 128)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-64) true)))
            (Tree.witness (-25000000 / 319601) true))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.witness (-25000000 / 319601) true)
          (Tree.witness (7642543 / 50000000) false))))
    (Tree.witness (-258869541 / 100000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRL : Exterior false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (96 / 35) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    (Tree.witness (96 / 35) false)
                    (Tree.witness (-64) true))))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (96 / 35) false))
              (Tree.witness (7642543 / 50000000) false)))))
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 25) false)
          (Tree.witness (7642543 / 50000000) false))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-258869541 / 100000000) false))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 35) false)
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.witness (96 / 35) false)))
                    (Tree.witness (-64 / 25) false))
                  (Tree.witness (96 / 35) false)))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.witness (-64 / 25) false))
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.witness (-258869541 / 100000000) false))))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRR : Exterior false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) 0 = (⟨(31 / 128), (63 / 256), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) 0 = (⟨(63 / 256), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (91 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 3 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (91 / 128), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-103 / 128), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-103 / 128), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (45 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (45 / 64), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-64) true))
          (Tree.witness (7642543 / 50000000) false)))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRLLRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLLR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRLL_checked : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLL
private def cover3RLLRLRLRLLLLRRRRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.witness (7642543 / 50000000) false))
      (Tree.witness (-258869541 / 100000000) false))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-31901933 / 100000000) true)
    (Tree.witness (-25000000 / 319601) true))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRRRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31901933 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.split
            (Tree.witness (-25000000 / 319601) true)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-25000000 / 319601) true))))
        (Tree.witness (7642543 / 50000000) false)))
    (Tree.witness (7642543 / 50000000) false))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLRTree : Tree :=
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
                    (Tree.witness (-25000000 / 319601) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-61 / 192) true))
                        (Tree.witness (7642543 / 50000000) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-25000000 / 319601) true)
                            (Tree.witness (7642543 / 50000000) false))
                          (Tree.witness (-25000000 / 319601) true))
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.split
                            (Tree.witness (-25000000 / 319601) true)
                            (Tree.witness (7642543 / 50000000) false))))))
                  Tree.localLeaf)
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (2169851 / 800000) false)))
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
                                  Tree.localLeaf)
                                (Tree.witness (7642543 / 50000000) false))
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (7642543 / 50000000) false)
                                  Tree.localLeaf)
                                (Tree.witness (7642543 / 50000000) false)))
                            (Tree.split
                              (Tree.witness (7642543 / 50000000) false)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (7642543 / 50000000) false)
                                  Tree.localLeaf)
                                (Tree.witness (7642543 / 50000000) false)))))
                        (Tree.witness (7642543 / 50000000) false)))
                    (Tree.witness (7642543 / 50000000) false))
                  Tree.localLeaf)
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  Tree.localLeaf))))
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (2169851 / 800000) false))
                (Tree.split
                  Tree.localLeaf
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (2169851 / 800000) false)))))))
        (Tree.split
          (Tree.witness (7642543 / 50000000) false)
          (Tree.witness (-31901933 / 100000000) true)))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRLLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRLRTree : Tree :=
  (Tree.witness (-31901933 / 100000000) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRRRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLLTree : Tree :=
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
      (Tree.witness (-258869541 / 100000000) false)))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) 0 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRLTree : Tree :=
  (Tree.witness (-25000000 / 319601) true)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRL : Exterior false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLLTree : Tree :=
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
                (Tree.witness (-25000000 / 319601) true)))
            Tree.localLeaf))
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-258869541 / 100000000) false)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            Tree.localLeaf)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            Tree.localLeaf)
                          (Tree.witness (7642543 / 50000000) false))
                        (Tree.witness (-258869541 / 100000000) false))
                      (Tree.witness (7642543 / 50000000) false)))
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false)))
            Tree.localLeaf)
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            Tree.localLeaf))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.witness (-25000000 / 319601) true)
      (Tree.split
        (Tree.split
          (Tree.split
            Tree.localLeaf
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-25000000 / 319601) true))
              (Tree.witness (2169851 / 800000) false)))
          (Tree.split
            Tree.localLeaf
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (-31901933 / 100000000) true))
                (Tree.split
                  (Tree.witness (-25000000 / 319601) true)
                  (Tree.split
                    Tree.localLeaf
                    (Tree.split
                      (Tree.witness (-25000000 / 319601) true)
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.witness (-25000000 / 319601) true))))))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (2169851 / 800000) false)))))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLLTree (by decide +kernel)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-31901933 / 100000000) true))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-31901933 / 100000000) true)))
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (7642543 / 50000000) false))))
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-258869541 / 100000000) false)
                              (Tree.split
                                (Tree.witness (2169851 / 800000) false)
                                (Tree.witness (-258869541 / 100000000) false)))
                            (Tree.witness (2169851 / 800000) false))
                          (Tree.witness (-31901933 / 100000000) true)))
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
                            (Tree.witness (2169851 / 800000) false))))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.split
                          Tree.localLeaf
                          (Tree.witness (7642543 / 50000000) false))))
                    (Tree.witness (-31901933 / 100000000) true))))))
          (Tree.witness (-31901933 / 100000000) true))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRRTree : Tree :=
  (Tree.witness (-258869541 / 100000000) false)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 2 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRLR)

private def cover3RLLRLRLRLLLLRRRRRRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (7642543 / 50000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-25000000 / 319601) true))
      (Tree.split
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
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.witness (7642543 / 50000000) false))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 3 cover3RLLRLRLRLLLLRRRRRRRRRRRRRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRRR)

public theorem cover3RLLRLRLRLLLLRRRRRRRRRRR_checked : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRR
private def cover3RLLRLRLRRLLLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (2169851 / 800000) false))
      (Tree.witness (7642543 / 50000000) false)))

private theorem cover3RLLRLRLRRLLLLRRRLRRRR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRLRRRRTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRRLRRRR_checked : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRR
private def cover3RLLRLRLRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.witness (7642543 / 50000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 191) true)
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-64 / 61) true))
          (Tree.witness (7642543 / 50000000) false)))))

private theorem cover3RLLRLRLRRLLLLRRRR : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLLRRRRTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLLRRRR_checked : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRR
private def cover3RLLRLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 21) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.witness (7642543 / 50000000) false)
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLLR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover3RLLRLRLRRLLLRTree (by decide +kernel)

public theorem cover3RLLRLRLRRLLLR_checked : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLR
private def cover3RLLRLRLRRLLRLLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 cover3RLLRLRLRRLLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 3 cover3RLLRLRLRRLLRLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover3RLLRLRLRRLLRLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) 3 cover3RLLRLRLRRLLRLRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 cover3RLLRLRLRRLLRLRRLLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRLTree : Tree :=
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
                    (Tree.witness (-258869541 / 100000000) false)
                    (Tree.witness (2169851 / 800000) false))))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (2169851 / 800000) false))))
      (Tree.witness (2169851 / 800000) false))
    (Tree.witness (2169851 / 800000) false))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) 3 cover3RLLRLRLRRLLRLRRLLRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (2169851 / 800000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (192 / 71) false))
      (Tree.witness (2169851 / 800000) false)))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 cover3RLLRLRLRRLLRLRRLLRRLLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLLTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) 3 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (2169851 / 800000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.split
      (Tree.split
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
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (2169851 / 800000) false)))))
        (Tree.witness (2169851 / 800000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (-258869541 / 100000000) false))
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-96 / 37) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-96 / 37) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.split
                    (Tree.witness (7642543 / 50000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7642543 / 50000000) false)
                        (Tree.split
                          (Tree.witness (-258869541 / 100000000) false)
                          (Tree.split
                            (Tree.witness (7642543 / 50000000) false)
                            (Tree.witness (-258869541 / 100000000) false))))
                      (Tree.witness (7642543 / 50000000) false))))
                (Tree.witness (-31901933 / 100000000) true)))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-258869541 / 100000000) false)))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-31901933 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.split
                (Tree.witness (-258869541 / 100000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (2169851 / 800000) false)))))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLL : Exterior false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLRTree : Tree :=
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

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLR : Exterior false false (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) :=
  check_sound false false (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) 0 = (⟨(1 / 4), (65 / 256), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) 0 = (⟨(65 / 256), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (97 / 128), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (97 / 128), (49 / 64)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (97 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 3 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (97 / 128), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-99 / 128), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-99 / 128), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLRTree : Tree :=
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
          (Tree.witness (-25000000 / 319601) true))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.split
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
          (Tree.witness (-258869541 / 100000000) false)))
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
          (Tree.witness (-258869541 / 100000000) false)))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 2 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLRTree : Tree :=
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
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLR : Exterior false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLRTree : Tree :=
  (Tree.witness (192 / 71) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (49 / 64), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31901933 / 100000000) true)
                  (Tree.witness (-258869541 / 100000000) false))
                (Tree.split
                  (Tree.witness (7642543 / 50000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7642543 / 50000000) false)
                      (Tree.split
                        (Tree.witness (-258869541 / 100000000) false)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-258869541 / 100000000) false))))
                    (Tree.witness (7642543 / 50000000) false))))
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (2169851 / 800000) false)
                    (Tree.witness (-31901933 / 100000000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (2169851 / 800000) false)
                            (Tree.witness (-31901933 / 100000000) true))
                          (Tree.witness (-258869541 / 100000000) false))
                        (Tree.witness (192 / 71) false))
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.split
                          (Tree.witness (7642543 / 50000000) false)
                          (Tree.witness (-258869541 / 100000000) false)))
                      (Tree.split
                        (Tree.witness (-31901933 / 100000000) true)
                        (Tree.witness (2169851 / 800000) false)))))))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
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
            (Tree.witness (7642543 / 50000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-31901933 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (2169851 / 800000) false))
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (2169851 / 800000) false)))
    (Tree.split
      (Tree.witness (7642543 / 50000000) false)
      (Tree.witness (-31901933 / 100000000) true)))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 2 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) false)
            (Tree.split
              (Tree.witness (-96 / 37) false)
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 37) false)
                  (Tree.witness (7642543 / 50000000) false))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-258869541 / 100000000) false)
            (Tree.split
              (Tree.witness (-258869541 / 100000000) false)
              (Tree.witness (192 / 71) false)))
          (Tree.split
            (Tree.witness (-96 / 37) false)
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-258869541 / 100000000) false)))))
        (Tree.witness (-258869541 / 100000000) false))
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
                      (Tree.witness (-96 / 37) false)
                      (Tree.witness (2169851 / 800000) false))
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31901933 / 100000000) true)
                      (Tree.witness (7642543 / 50000000) false))
                    (Tree.witness (192 / 71) false)))
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (2169851 / 800000) false))))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRL : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-97 / 128), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-97 / 128), (3 / 4), (49 / 64)⟩ : Box) 3 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRLTree (by decide +kernel)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-258869541 / 100000000) false)
      (Tree.witness (29 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-31901933 / 100000000) true)
        (Tree.witness (-258869541 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-31901933 / 100000000) true)
                (Tree.witness (-258869541 / 100000000) false))
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.witness (2169851 / 800000) false)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (2169851 / 800000) false))))))
          (Tree.split
            (Tree.witness (7642543 / 50000000) false)
            (Tree.witness (-31901933 / 100000000) true)))
        (Tree.witness (-258869541 / 100000000) false))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-97 / 128), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-97 / 128), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 3 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLR : Exterior false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-97 / 128), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 2 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-97 / 128), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLL : Exterior false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-33 / 128), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 1 = (⟨(1 / 4), (33 / 128), (-33 / 128), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (7642543 / 50000000) false))
            (Tree.witness (-258869541 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (7642543 / 50000000) false))
            (Tree.split
              (Tree.witness (-96 / 37) false)
              (Tree.witness (7642543 / 50000000) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (2169851 / 800000) false)
            (Tree.witness (-96 / 37) false))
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
              (Tree.witness (-192 / 73) false)
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.split
                  (Tree.witness (-258869541 / 100000000) false)
                  (Tree.witness (7642543 / 50000000) false)))))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7642543 / 50000000) false)
                (Tree.witness (2169851 / 800000) false))
              (Tree.witness (7642543 / 50000000) false)))))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLR : Exterior false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) :=
  check_sound false false (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRL : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(1 / 4), (33 / 128), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 0 = (⟨(33 / 128), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2169851 / 800000) false)
        (Tree.witness (-31901933 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2169851 / 800000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31901933 / 100000000) true)
                    (Tree.witness (2169851 / 800000) false))
                  (Tree.witness (2169851 / 800000) false)))
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.witness (2169851 / 800000) false)
              (Tree.witness (-96 / 37) false)))
          (Tree.witness (2169851 / 800000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31901933 / 100000000) true)
              (Tree.witness (-258869541 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 71) false)
                (Tree.witness (-31901933 / 100000000) true))
              (Tree.witness (-192 / 73) false)))
          (Tree.split
            (Tree.witness (-31901933 / 100000000) true)
            (Tree.witness (8 / 3) false)))))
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
                    (Tree.witness (-192 / 73) false)
                    (Tree.witness (192 / 71) false))
                  (Tree.witness (2169851 / 800000) false))))
            (Tree.witness (2169851 / 800000) false))
          (Tree.witness (2169851 / 800000) false)))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (49 / 64), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (49 / 64), (25 / 32)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLRR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (49 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 3 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (49 / 64), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLLR : Exterior false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-49 / 64), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-49 / 64), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLL : Exterior false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-17 / 64), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 = (⟨(1 / 4), (17 / 64), (-17 / 64), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRLRTree : Tree :=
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
              (Tree.witness (7642543 / 50000000) false)))
          (Tree.witness (2169851 / 800000) false))
        (Tree.witness (2169851 / 800000) false))))

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRLR : Exterior false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) :=
  check_sound false false (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 = (⟨(1 / 4), (17 / 64), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 = (⟨(17 / 64), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRLR)

private def cover3RLLRLRLRRLLRLRRLLRRLLRRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLLRRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRLLRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (25 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (25 / 32), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLRR)


private theorem cover3RLLRLRLRRLLRLRRLLRRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLLR)

private def cover3RLLRLRLRRLLRLRRLLRRLRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRLR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) :=
  check_sound false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRLR)

private def cover3RLLRLRLRRLLRLRRLLRRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLLRRR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRLLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRLLRR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (13 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (13 / 16), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRRR)


private theorem cover3RLLRLRLRRLLRLRRLLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLRR)


private theorem cover3RLLRLRLRRLLRLRRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLLR)

private def cover3RLLRLRLRRLLRLRRLRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRLR : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover3RLLRLRLRRLLRLRRLRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRLRRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRLR)

private def cover3RLLRLRLRRLLRLRRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRLRRR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover3RLLRLRLRRLLRLRRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLRLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLRLRRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRRR)


private theorem cover3RLLRLRLRRLLRLR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLRLRL) (hr.symm ▸ cover3RLLRLRLRRLLRLRR)


private theorem cover3RLLRLRLRRLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLRLL) (hr.symm ▸ cover3RLLRLRLRRLLRLR)

private def cover3RLLRLRLRRLLRRTree : Tree :=
  (Tree.witness (2169851 / 800000) false)

private theorem cover3RLLRLRLRRLLRR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover3RLLRLRLRRLLRRTree (by decide +kernel)


private theorem cover3RLLRLRLRRLLR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLRL) (hr.symm ▸ cover3RLLRLRLRRLLRR)

public theorem cover3RLLRLRLRRLLR_checked : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover3RLLRLRLRRLLR

end CFM.Five.PhaseCover
