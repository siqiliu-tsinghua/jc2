module

public import J2.Octuple.Propagation
public import J2.Poles.NextDiagonal

/-! # No further split after the main reverse center -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r : ℕ}

/-- Read a subsequent exterior face in the coordinates of an integral one.
The new inward slope is (v₀-pv₁)/v₀. -/
theorem Shares.next {v : Weight} {L : ℤ} (hp : 0 < p)
    (hf : Level (dir p 1) P m) (hn : l*p+k = m)
    (h : Shares (reindex (dir p 1) m 1 P) k q)
    (hy : 0 < v 1) (hx : p*v 1 < v 0) (hl : L = v 0*l+v 1*k)
    (ht : Top v P L) (x : K) : k ∣ q*(faceCol v L P).rootMultiplicity x := by
  let a := (v 0-p*v 1).toNat
  let b := (v 0).toNat
  have hp' : 0 < (p:ℤ) := by omega
  have hv := mul_pos hp' hy
  have ha : (a:ℤ) = v 0-p*v 1 := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ) = v 0 := Int.toNat_of_nonneg (by omega)
  let W := dir (p*v 0) (p*v 1)
  have hw (d : Exponent) : wt W d = p*wt v d := by
    rw [wt_pair v,wt_dir]
    ring
  have hg : Bound W P (p*L) := by
    intro d hd
    rw [hw]
    exact mul_le_mul_of_nonneg_left (ht.bound d hd) hp'.le
  have hm : (m:ℤ) = l*(p:ℤ)+k := by exact_mod_cast hn.symm
  have h₀ : Bound (dir p 1) P m := by simpa [Level] using hf
  have he (d : Exponent) (hd : d ∈ P.support) :
      -((a:ℤ)*k)-wt (inward a b) (idx ((m:ℤ)-wt (dir p 1) d).toNat (d 1)) =
      p*L-wt W d := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h₀ _ hd)),
      wt_dir,wt_dir,hm,hl,ha,hb]
    ring
  have h₁ : Bound (inward a b) (reindex (dir p 1) m 1 P) (-((a:ℤ)*k)) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := reindex_hit hd
    exact sub_nonneg.mp (by rw [he t ht]; exact sub_nonneg.mpr (hg t ht))
  have heq : reindex (inward a b) (-((a:ℤ)*k)) 1 (reindex (dir p 1) m 1 P) =
      reindex W (p*L) 1 P := by
    rw [P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,he d hd]
  have hc := congrArg border heq
  rw [h₁.border_reindex,hg.border_reindex,rescale_face hp'.ne' hw rfl] at hc
  unfold faceCol
  rw [← hc]
  exact h (a := a) (b := b) (by omega) (by omega) h₁ x

private theorem impossible (hp : 0 < p) (hu : p ≤ 4) (he : k+6*p = 54)
    (hr : 0 < r) (hd : 6 ∣ r) (hl : (p+1)*r ≤ k)
    (hq : q = 3 ∨ q = 2 ∧ p = 4) (hs : k ∣ q*r) : False := by
  rcases hq with rfl|⟨rfl,rfl⟩
  · rw [show k = 54-6*p by omega] at hs
    interval_cases p <;> norm_num at hs hl <;> omega
  · rw [show k = 30 by omega] at hs
    omega

variable [CharZero K] [IsAlgClosed K]

theorem terminal (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (o : OuterOrders P 54 6) (hp : 0 < p) (hp' : p ≤ 7) (he : k+6*p = 54)
    (hf : Level (dir p 1) P 54) (hz : (faceCol (dir p 1) 54 P).rootMultiplicity 0 = k) :
    Bound (axis 0) P 6 := by
  by_contra hn
  have ho : Top (dir p 1) P 54 := top_of_mem hf o.vertex (by simp [wt_idx])
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ :=
    next_from_integral (m := 54) hp ho hz (l := 6) (by omega) hn
  have hv : 0 < v 0 := (mul_pos (Int.natCast_pos.mpr hp) hy).trans hx
  have hL : v 0*(6:ℤ) < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by omega))
  have hg : Gaps (p+1) (faceCol v L P) := Poles.separated hy hx
  obtain ⟨x,_,hr,hr'⟩ := hg.order_at_zero (ht.faceCol_ne hv.ne') (by omega)
  have hdv := o.orders hy hv.ne' hL ht x
  have hlim : p ≤ 4 := by
    have := Nat.mul_le_mul_left (p+1) (Nat.le_of_dvd hr hdv)
    omega
  obtain ⟨q,hq,hs⟩ := propagate h s hp hlim he hf hz
  exact impossible hp hlim he hr hdv (by omega) hq
    (hs.next hp hf (l := 6) (by omega) hy hx hl ht x)

end J2.Octuple
