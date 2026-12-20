module

public import J2.ThreeEightyNine.TwoRegion
public import J2.Local.Translate

/-! # The allowed fractional splits after moving the first center -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

/-- A nonintegral split has at least one full orbit. The last
constraint comes from the integral pole of the local equation. -/
structure Cut (k i j : ℕ) : Prop where
  pos : 0 < i
  denom : 0 < j
  cop : i.Coprime j
  size : 6*j ≤ k
  pole : ∃ l : ℕ, 0 < l ∧ l < k ∧ 6 ∣ l ∧ (6*j+l ≤ k ∨ j*l ≤ k) ∧
    j*54-i*k ∣ (j*3+i)*l

namespace Region

omit [CharZero K] [IsAlgClosed K] in
theorem split (h : Region P k) (hi : 0 < i) (hw : Wide (front P k i j)) :
    J2.Split P P (front P k i j) 1 1 k i j := by
  refine ⟨hw.ne,homogeneous_face _ _ _,hw,h.start.front_height hi j,1,1,
    one_ne_zero,one_ne_zero,?_⟩
  simp

theorem cut (h : Region P k) (hi : 0 < i) (hj : 0 < j) (hc : i.Coprime j)
    (he : i*k < j*54) (hp : Bound (inward i j) P (-((i:ℤ)*k)))
    (hw : Wide (front P k i j))
    (hf : ∀ w : K, (col (front P k i j)).rootMultiplicity w ≠ k) :
    Cut k i j ∧ ∀ w : K,
      let l := (border (reindex (inward i j) (-((i:ℤ)*k)) 1 P)).rootMultiplicity w
      l < k ∧ (6*j+l ≤ k ∨ j*l ≤ k) := by
  have hs := h.split hi hw
  let f := col (front P k i j)
  have hd : f.natDegree = k := hs.degree hj
  have ho (w : K) : 6 ∣ f.rootMultiplicity w := h.orders hi hj he hp w
  have hl (w : K) : f.rootMultiplicity w < k :=
    lt_of_le_of_ne ((order_le_degree _ w).trans_eq hd) (hf w)
  have hg : Gaps j f := hs.column_gaps hc
  obtain ⟨t,_,ht,hm⟩ := hg.order_at_zero (hs.col_ne hj) ((hl _).trans_eq hd.symm)
  have hm' : 6*j+f.rootMultiplicity 0 ≤ k := by
    have := Nat.mul_le_mul_left j (Nat.le_of_dvd ht (ho t))
    rw [hd] at hm
    omega
  have hh (w : K) : 6*j+f.rootMultiplicity w ≤ k ∨ j*f.rootMultiplicity w ≤ k := by
    by_cases he' : w = 0
    · exact Or.inl (he' ▸ hm')
    exact Or.inr ((hg.order_bound he').trans_eq hd)
  obtain ⟨U,D,hD,hq⟩ := h.source
  have ht := layer_of_top (h.start.top hp) 54
  have hE : 0 < (j:ℤ)*54+ -((i:ℤ)*k) := by
    rw [← sub_eq_add_neg,sub_pos]; exact_mod_cast he
  obtain ⟨N,L,hneg,_⟩ := ht.negative (by omega) hE (h.positive.trans_eq hd.symm) hD hq
    (by norm_num; omega)
  obtain ⟨z,hz,hdiv⟩ := hneg.integral (fun z => ((hl z).trans_eq hd.symm).ne)
  rw [show ((j:ℤ)*54+ -((i:ℤ)*k)).toNat = j*54-i*k by
    rw [← sub_eq_add_neg,← Nat.cast_mul]; omega,
    show ((i:ℤ)-j*(54+81-↑(138:ℕ))).toNat = j*3+i by omega] at hdiv
  rw [hp.border_reindex]
  exact ⟨⟨hi,hj,hc,by omega,⟨f.rootMultiplicity z,hz,hl z,ho z,hh z,hdiv⟩⟩,
    fun w => ⟨hl w,hh w⟩⟩

theorem fractional (h : Region P k) (hi : 0 < i) (hj : 1 < j) (hc : i.Coprime j)
    (he : i*k < j*54) (hp : Bound (inward i j) P (-((i:ℤ)*k)))
    (hw : Wide (front P k i j)) : Cut k i j :=
  (h.cut hi (by omega) hc he hp hw fun _ he' =>
    hj.ne' ((h.split hi hw).integer (by omega) hc h.positive he')).1

end Region

theorem Region.translate (h : Region P k) (hk : k = 18 ∨ k = 24)
    (hp : Bound (inward 1 1) P (-(k:ℤ))) :
    ∃ c : K, Bound (inward 1 1) (subst (x K) (shiftY 1 c) P) (-(k:ℤ)) ∧
      MonoAt (front (subst (x K) (shiftY 1 c) P) k 1 1) 0 k := by
  have hp' : Bound (inward ↑(1:ℕ) 1) P (-((↑(1:ℕ):ℤ)*k)) := by simpa
  by_cases hw : Wide (front P k 1 1)
  · have hf : ∃ c, (col (front P k 1 1)).rootMultiplicity c = k := by
      by_contra! hn
      obtain ⟨_,_,_,_,s⟩ := (h.cut (i := 1) (j := 1) (by decide) (by decide) (by decide)
        (by omega) hp' hw hn).1
      obtain ⟨l,hl,hl',hd,_,he⟩ := s
      rcases hk with rfl|rfl <;> norm_num at he <;> omega
    obtain ⟨c,hc⟩ := hf
    obtain ⟨hb,ht⟩ := shiftY_front hp' c
    refine ⟨c,by simpa using hb,?_⟩
    rw [ht]
    exact (h.split (by decide) hw).translate hc
  have hv : idx 0 k ∈ (front P k 1 1).support :=
    mem_face_iff.mpr ⟨h.start.mem,by simp [wt_idx]⟩
  have hm : MonoAt (front P k 1 1) 0 k := by
    apply monoAt_of_unique (MvPolynomial.support_nonempty.mp ⟨_,hv⟩)
    intro m hm
    by_contra hn
    apply hw
    exact ⟨_,hm,_,hv,hn⟩
  exact ⟨0,by simpa [shiftY],by simpa [shiftY]⟩

theorem Region.beyond (h : Region P 24) (hp : Bound (inward 1 1) P (-24))
    (hm : MonoAt (front P 24 1 1) 0 24) :
    Bound (inward 3 2) P (-72) := by
  obtain ⟨i,j,hi,hj,he,hb,hw⟩ := slope h.start h.positive (by decide : 0 < 54)
  by_cases ht : 3*j ≤ 2*i
  · exact weaken (u:=3) (v:=2) hb hj (by omega)
  obtain ⟨hc,hs⟩ := hw (by omega)
  have hh := hs.after (a:=1) hi hj (by simpa) hm
  obtain ⟨_,_,_,hl,hp⟩ := h.fractional hi (by omega) hc (by omega) hb hs
  obtain ⟨l,h1,h2,h3,h4,h5⟩ := hp
  have : (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 4) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at h5 <;> omega

end J2.ThreeEightyNine.Eights
