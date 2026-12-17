module

public import J2.TripleSeven.Residues
public import J2.TripleSeven.Small
public import J2.TripleSeven.Large
public import J2.Path.Witness

/-! # From the characteristic zero faces to the two finite elimination certificates -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Good IsLocalRing

variable {K : Type*} [Field K] {P Q H : Plane K} {a t z b c d J D E : K} {e r s : ℕ}

theorem MonicPair.ordinary [IsAlgClosed K] (g : MonicPair r s P Q c d t D E J)
    (hn : entry P 0 (r-2) ≠ 0) :
    ∃ (U V : Plane K) (a b t D E J : K), MonicPair r s U V a b t D E J ∧
      Fixed r s U V ∧ entry U 0 (r-2) = 1 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (entry P 0 (r-2)) (by decide : 0 < 2)
  have hn' : v ≠ 0 := by intro h; simp [h] at hv; exact hn hv.symm
  obtain ⟨_,_,_,_,_,_,w⟩ := g.scale hn'
  obtain ⟨U,V,f,hf,hp,_⟩ := w.fix
  refine ⟨U,V,_,_,_,_,_,_,f,hf,?_⟩
  rw [hp]
  have hh := g.ratio
  unfold Ratio at hh
  exact scaled_value hn' (by omega) hv.symm

variable [CharZero K] [IsAlgClosed K]

theorem Small.ordinary (g : MonicPair 7 12 P Q c d t D E J)
    (hf : Fixed 7 12 P Q) (hp : entry P 0 5 = 1) : False := by
  have hv := g.seven
  rw [hp] at hv
  obtain ⟨A,hA,hb,hz,hu,hv,hw,hl,hm,hj⟩ := hv.residues
  have h : Point small A P Q c d t D E J := by
    refine ⟨g.toTable,hf,?_,?_,?_⟩
    · intro i hi
      change i < 8 at hi
      interval_cases i <;> norm_num [small,large]
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · exact hz
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · exact hb
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · rw [hp]
        exact Red.one A
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · rw [g.p]
        exact Red.one A
    · intro i hi
      change i < 13 at hi
      interval_cases i <;> norm_num [small,large]
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hm
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hl
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hw
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hv
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hu
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · rw [g.q]
        exact Red.one A
    · norm_num [small,large]; exact hj
  obtain ⟨_,_,_,_,_,_,_,red⟩ := h.normalize g.en
  exact impossible red

theorem Large.ordinary (g : MonicPair 5 14 P Q c d t D E J)
    (hf : Fixed 5 14 P Q) (hp : entry P 0 3 = 1) : False := by
  have hv := g.five
  rw [hp] at hv
  obtain ⟨A,hA,hb,hu,hv,hw,hl,hm,hn,hj⟩ := hv.residues
  have h : Point large A P Q c d t D E J := by
    refine ⟨g.toTable,hf,?_,?_,?_⟩
    · intro i hi
      change i < 6 at hi
      interval_cases i <;> norm_num [small,large]
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · exact hb
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · rw [hp]
        exact Red.one A
      · rw [g.left.blank (by decide)]
        exact Red.zero A
      · rw [g.p]
        exact Red.one A
    · intro i hi
      change i < 15 at hi
      interval_cases i <;> norm_num [small,large]
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hn
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hm
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hl
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hw
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hv
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · exact hu
      · rw [g.right.blank (by decide)]
        exact Red.zero A
      · rw [g.q]
        exact Red.one A
    · norm_num [small,large]; exact hj
  obtain ⟨_,_,_,_,_,_,_,red⟩ := h.normalize g.en
  exact impossible red

theorem Actual.small (g : Actual 7 12 P Q c d t D E J) : False := by
  obtain ⟨_,_,_,h⟩ := g.monic
  obtain ⟨_,_,_,_,_,_,_,_,w,f,hp⟩ := h.ordinary (h.seven.active h.jn)
  exact Small.ordinary w f hp

theorem exclude (g : Routed P Q H z 7 12 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := input (.inl ⟨rfl,rfl⟩) g.toBranch
  obtain ⟨_,_,_,_,_,_,_,_,w⟩ := h.actual
  exact w.small

end J2.TripleSeven
