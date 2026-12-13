module

public import J2.Poles.BridgeJet
public import J2.Poles.MonicChart

/-! # Carrying both transfer divisibilities across an adjacent integral side

The weight of a monomial is changed by a constant in the inner chart.
In particular its outer face has the very same column polynomial. The
orders there must meet the divisibilities from *both* columns, even
after the intervening shears.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Poles

variable {K : Type*} [Field K] {P Q : Plane K}
    {w : Weight} {A : ℤ} {m n i l : ℕ}

theorem Top.adjacent (h : Top w P A) (hx : w 0 ≠ 0)
    (hb : Bound (inward 1 1) P (-(n:ℤ))) :
    let v := dir (w 0) (w 1 - w 0)
    Top v (inner n P) (A-n*w 0) ∧
      faceCol v (A-n*w 0) (inner n P) = faceCol w A P := by
  let v := dir (w 0) (w 1 - w 0)
  have hw (d : Exponent) (hd : d ∈ P.support) :
      wt v (idx (-(n:ℤ)-wt (inward 1 1) d).toNat (d 1)) = wt w d-n*w 0 := by
    unfold v
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hb d hd)),
      wt_inward,wt_pair]
    ring
  have he : faceCol v (A-n*w 0) (inner n P) = faceCol w A P := by
    rw [faceCol,faceCol,inner,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [reindex_monomial,face_monomial,hw _ hd,sub_left_inj]
    split
    · simp [monomial_pair]
    · rfl
  refine ⟨⟨?_,?_⟩,he⟩
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := reindex_hit ht
    exact (hw d hd).trans_le (sub_le_sub (h.bound d hd) le_rfl)
  · intro hz
    apply h.faceCol_ne hx
    rw [← he,faceCol,hz,map_zero]

theorem Poles.inner_shift (h : Bound (inward 1 1) P (-(n:ℤ))) (hi : 1 < i) (z : K) :
    Bound (inward 1 1) (subst (x K) (shiftY i z) P) (-(n:ℤ)) ∧
    border (inner n (subst (x K) (shiftY i z) P)) = border (inner n P) := by
  have hx := bound_x K (inward 1 1)
  have hy := bound_shiftY (n := i) (w := inward 1 1)
    (by rw [inward_zero,inward_one]; omega) z
  have hb := h.subst hx hy
  refine ⟨hb,?_⟩
  rw [inner,inner,hb.border_reindex,h.border_reindex,h.face_subst hx hy]
  have hf : face (inward 1 1) (inward 1 1 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(isWeightedHomogeneous_X K (inward 1 1) 1).weightedHomogeneousComponent_same]
    have hn := ((hx.pow i).C_mul z).face_zero (by simp; omega : (i:ℤ)*inward 1 1 0 < inward 1 1 1)
    rw [hn,add_zero]
  rw [hf,(isWeightedHomogeneous_X K (inward 1 1) 0).weightedHomogeneousComponent_same]
  simp

namespace Poles
variable {E F c d G H : ℕ}

def Orders (P : Plane K) (E F c : ℕ) : Prop :=
  ∀ ⦃w : Weight⦄ ⦃A : ℤ⦄, 0 < w 1 → w 0 ≠ 0 → w 0*E < A → Top w P A → ∀ z : K,
    (E:ℤ) ∣ F*((faceCol w A P).rootMultiplicity z:ℤ) ∧
    (E:ℤ) ∣ c*((faceCol w A P).rootMultiplicity z:ℤ)

theorem orders [CharZero K] [IsAlgClosed K] {J : K} (hp : border P ≠ 0)
    (hq : border Q ≠ 0) (h₀ : 0 < (border P).rootMultiplicity 0)
    (hl : (border P).rootMultiplicity 0 < (border P).natDegree)
    (he : 0 < E) (hc : 0 < c) (hd : E < c*(border P).natDegree)
    (hn : J ≠ 0) (hi : i+c = E+F)
    (hj : localJac E F P Q = C J*x K^i) : Orders P E F c := by
  have ht : Tall P E c (border P) := ⟨by omega,by omega,layer_border rfl hp _,
    not_full_of_order hp h₀ hl,by exact_mod_cast hd⟩
  exact (ht.outer (layer_border rfl hq _) hn (by omega) hj).2

theorem Orders.pure_adjacent [IsAlgClosed K] (h : Orders P m F c)
    (h' : Orders (inner n P) E G d) (he : E+n = m)
    (step : ∀ u : ℕ, (m:ℤ) ∣ F*(u:ℤ) → (m:ℤ) ∣ c*(u:ℤ) →
      (E:ℤ) ∣ G*(u:ℤ) → (E:ℤ) ∣ d*(u:ℤ) → m ∣ u)
    (hi : Bound (inward 1 1) P (-(n:ℤ))) (hm : 0 < m)
    (hv : idx 0 m ∈ P.support) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have ht := top_of_mem hp hv (by simp [wt_idx])
  have hn := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree hv hx (hx.trans hy)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree hn,hd]; simp [hm.ne'])
  have hh : w 0*m < m*w 1 := by rw [mul_comm (w 0)]; exact mul_lt_mul_of_pos_left hy (by omega)
  have hu := h (hx.trans hy) hx.ne' hh ht z
  obtain ⟨hv',hs⟩ := ht.adjacent hx.ne' hi
  have hw := h' (by simp; omega) (by simp [hx.ne']) (by
    rw [dir_zero,lt_sub_iff_add_lt,mul_comm (n:ℤ),← mul_add,← Nat.cast_add,he]
    exact hh) hv' z
  rw [hs] at hw
  have hl := Nat.le_of_dvd ((Polynomial.rootMultiplicity_pos hn).mpr hz)
    (step _ hu.1 hu.2 hw.1 hw.2)
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) hl)⟩

theorem lower_until_one [CharZero K] (A : Plane K → Plane K → Prop)
    (base : A P Q) (hm : 0 < m)
    (next : ∀ {U V : Plane K} {j : ℕ} (z : K), 1 < j → A U V →
      A (subst (x K) (shiftY j z) U) (subst (x K) (shiftY j z) V))
    (pure : ∀ {U V : Plane K} {w : Weight}, A U V → 0 < w 0 → w 0 < w 1 →
      Level w U m → ∃ z : K, PureRow w U m z)
    (hl : 1 ≤ l) (hp : Level (dir 1 l) P m) :
    ∃ U V, A U V ∧ Level (dir 1 1) U m := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base => exact ⟨P,Q,base,hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := pure base (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have hh := next (j := r+1) z (by omega) base
    refine ih hh (advance hb hf hm (by simp) rfl (by simp) ?_)
    intro u t h₁ h₂ h₃
    apply pure hh _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : 1 ≤ (r:ℤ) := by omega
      nlinarith

end Poles

end J2
