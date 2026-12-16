module

public import J2.SixPair.Tail
public import J2.SevenOrbit.Reverse
public import J2.Cusp.Terminal

/-! # Transporting the first nonzero coefficient into both reverse charts -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue Pivot

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {n m e l p : ℕ}

def delta (v : K) (e : ℕ) (U V : Plane K) :=
  V^2-U^3-MvPolynomial.C v*(x K^e*U)

theorem reversed_degree (hp : Bound (dir n 1) P m) (hn : 0 < n)
    (hd : (border P).natDegree = m) (hm : 0 < m) :
    (border (retreat 1 n m P)).natDegree = m := by
  have hh : idx 0 m ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < (border P).natDegree by omega))
  rw [retreat,Nat.cast_one,hp.border_reindex]
  change (faceCol (dir n 1) m P).natDegree = m
  have ha : Bound (dir n 1) P (m*dir n 1 1) := by simpa using hp
  simpa only [dir_one,mul_one] using ha.faceCol_degree hh (by simp [hn]) (by simp)

theorem reversed_tail (hp : Bound (dir n 1) P 28) (hq : Bound (dir n 1) Q 42)
    (ht : tail v P Q = x K^29*T) (hd : (border T).natDegree = 26)
    (hn : 0 < n) (he : 28*n+e = 56) (hl : 29*n+l = 84) (hi : i+26 = l) :
    let D := delta v e (retreat 1 n 28 P) (retreat 1 n 42 Q)
    Bound (dir 1 1) D l ∧ entry D i 26 ≠ 0 := by
  have hx : Bound (dir n 1) (x K^28) 56 :=
    ((bound_x K _).pow 28).mono (by rw [dir_zero]; omega)
  have hw : Bound (dir n 1) (x K^29*T) 84 := by
    rw [← ht,tail]
    exact ((hq.pow 2).sub (hp.pow 3)).sub ((hx.mul hp).C_mul v)
  have hu : Bound (dir n 1) T l := hw.unpad_dir.mono (by omega)
  have hv : retreat 1 n 84 (tail v P Q) =
      delta v e (retreat 1 n 28 P) (retreat 1 n 42 Q) := by
    have h₁ : reindex (dir n 1) 84 1 (Q^2) = retreat 1 n 42 Q^2 := hq.reindex_pow 1 2
    have h₂ : reindex (dir n 1) 84 1 (P^3) = retreat 1 n 28 P^3 := hp.reindex_pow 1 3
    have h₃ : reindex (dir n 1) 84 1 (x K^28*P) = x K^e*retreat 1 n 28 P := by
      have ha := hx.reindex_mul hp 1
      rw [SevenOrbit.index_x (n := e) (by rw [dir_zero]; omega)] at ha
      exact ha
    change reindex (dir n 1) 84 1 _ = _
    rw [tail,map_sub,map_sub,reindex_C_mul,h₁,h₂,h₃]
    rfl
  have hh : retreat 1 n 84 (tail v P Q) = retreat 1 n l T := by
    have ha := ((bound_x K (dir n 1)).pow 29).reindex_mul hu 1
    rw [SevenOrbit.index_x (n := 0) (by omega),pow_zero,one_mul,dir_zero,
      show (↑(29:ℕ) * (n:ℤ) + l) = 84 by omega] at ha
    rw [ht]
    exact ha
  dsimp only
  rw [← hv,hh]
  refine ⟨hu.dir_invert (by omega),?_⟩
  rw [retreat,Nat.cast_one,hu.dir_entry (i := 0) (by omega) (by omega),entry,← border_coeff,← hd,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < (border T).natDegree by omega))

theorem border_exact (hp : Bound (dir 1 1) (x K^i*P) m)
    (ht : entry (x K^i*P) i n ≠ 0) (he : i+n = m) : (border P).natDegree = n := by
  have hh : entry P 0 n ≠ 0 := by
    rw [← entry_pad P 0 n i,zero_add]; exact ht
  apply le_antisymm _ (le_natDegree_of_ne_zero (by rw [border_coeff]; exact hh))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  rw [border_coeff] at hn
  have := hp.unpad_dir _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem end_degree (hp : Bound (dir 1 1) P m) (ht : entry P 0 m ≠ 0) :
    (border P).natDegree = m :=
  border_exact (i := 0) (m := m) (by simpa using hp) (by simpa using ht) (by omega)

end J2.SixPair
