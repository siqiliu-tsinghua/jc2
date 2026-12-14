module

public import J2.DoubleTests.Grid
public import J2.Poles.OuterClock

/-! # Using orbit spacing to exclude an exterior pole -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}
    {d A u τ M g k : ℕ} {w : Weight} {q p : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem gaps (hs : Grid P A d E) (ha : d ∣ τ+A)
    (hy : τ*w 0 < w 1)
    (hu : (w 1-τ*w 0)*p < w 0*d) (t : ℤ) : Gaps (p+1) (faceCol w t P) := by
  intro i j hi hj hij
  obtain ⟨x,hx',hi'⟩ := profile_hit (i := 1) hi
  obtain ⟨y,hy',hj'⟩ := profile_hit (i := 1) hj
  obtain ⟨h₁,h₂⟩ := mem_face_iff.mp hx'
  obtain ⟨h₃,h₄⟩ := mem_face_iff.mp hy'
  rw [wt_pair,hi'] at h₂
  rw [wt_pair,hj'] at h₄
  have hi₁ := hs _ h₁
  have hj₁ := hs _ h₃
  rw [hi'] at hi₁
  rw [hj'] at hj₁
  have hb : (d:ℤ) ∣ (τ:ℤ)+A := by exact_mod_cast ha
  have hd : (w 0*d) ∣ (w 1-τ*w 0)*((j:ℤ)-i) := by
    convert mul_dvd_mul (dvd_refl (w 0))
      (dvd_sub (dvd_sub hi₁ hj₁) (dvd_mul_of_dvd_left hb ((j:ℤ)-i))) using 1
    linear_combination h₄-h₂
  have hle := Int.le_of_dvd (mul_pos (sub_pos.mpr hy) (by omega : 0 < (j:ℤ)-i)) hd
  have := lt_of_mul_lt_mul_left (hu.trans_le hle) (sub_nonneg.mpr hy.le)
  omega

def span (q k : ℕ) := if k = 1 then q else q-k

/-- A numerical sufficient condition preventing any first non-pure row
strictly above τ. The index u measures its root order in units of E. -/
def Spaced (c q τ d : ℕ) : Prop :=
  ∀ u ∈ Finset.Ico 1 q, (c*u+1)*(span q u) < (q+u)*(τ*(span q u)+d)

instance : Decidable (Spaced c q τ d) := by unfold Spaced; infer_instance

theorem Spaced.limit (h : Spaced c q τ d) (hk : 0 < k) (hk' : k < q)
    (hx : 0 < w 0) (hv : ((q:ℤ)+k)*w 1 ≤ (c*(k:ℤ)+1)*w 0) :
    (w 1-τ*w 0)*↑(span q k:ℕ) < w 0*d := by
  have ht := Int.ofNat_lt.mpr (h k (Finset.mem_Ico.mpr ⟨hk,hk'⟩))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul] at ht
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ q+k by omega)
  linear_combination (w 0)*ht+↑(span q k:ℕ)*hv

theorem order_gap (hq : m = q*E) (he : 0 < E) (hk : 0 < k) (hk' : k < q)
    (h : Gaps (span q k+1) f) (hf : f ≠ 0) (hm : f.natDegree = m)
    (hz : f.rootMultiplicity z = E*k) (ho : ∀ a, E ∣ f.rootMultiplicity a) : False := by
  subst m
  by_cases hn : z = 0
  · subst z
    obtain ⟨a,_,ha,hh⟩ := h.order_at_zero hf (by
      rw [hz,hm,mul_comm E]; exact Nat.mul_lt_mul_of_pos_right hk' he)
    have h₁ := Nat.le_of_dvd ha (ho a)
    rw [hm,hz,mul_comm E] at hh
    have h₂ := Nat.mul_le_mul_left (q-k+1) h₁
    have h₃ : (q-k+1)*f.rootMultiplicity a ≤ (span q k+1)*f.rootMultiplicity a :=
      Nat.mul_le_mul_right _ (by unfold span; split <;> omega)
    rw [Nat.add_mul,Nat.sub_mul] at h₂
    omega
  have hh := h.order_bound hn
  rw [hm,hz,mul_comm E,← mul_assoc] at hh
  have h₁ := Nat.le_of_mul_le_mul_right hh he
  unfold span at h₁
  split at h₁
  · subst k; omega
  · have h₂ := Nat.mul_le_mul_left (q-k) (show 2 ≤ k by omega)
    rw [Nat.add_mul] at h₁
    omega

theorem Spaced.pure (h : Spaced c q τ d) (ht : 0 < τ) (ha : d ∣ τ+A)
    (o : OuterOrders P m E) (hs : Grid P A d E) (hm : m = q*E) (hl : E < m)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hJ : J ≠ 0)
    (hc : n+c = E+F) (hc' : 0 < c)
    (hx : 0 < w 0) (hy : τ*w 0 < w 1) (hp : Level w P m) :
    ∃ a, PureRow w P m a := by
  have hw : w 0 < w 1 := (le_mul_of_one_le_left hx.le
    (show (1:ℤ) ≤ τ by omega)).trans_lt hy
  have he := o.ep
  have hd : w 0*E < m*w 1 := by
    rw [mul_comm (w 0)]
    exact (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hl) hx).trans
      (mul_lt_mul_of_pos_left hw (by omega))
  have ho := top_of_mem hp o.vertex (by simp [wt_idx])
  have hf := ho.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree o.vertex hx (hx.trans hw)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole hj hJ hc o.vertex (by omega)
    (hl.trans_le (Nat.le_mul_of_pos_left _ hc')) hx (hx.trans hw) hd hp hh
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq hdeg)
    (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  have horders := o.orders (hx.trans hw) hx.ne' hd ho
  obtain ⟨k,hk⟩ := horders z
  rw [hk] at hz hlt hdiv
  have hk₁ : 0 < k := Nat.pos_of_mul_pos_left hz
  rw [hm,mul_comm q] at hlt
  have hk₂ := Nat.lt_of_mul_lt_mul_left hlt
  have hb := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (Int.natCast_pos.mpr hz)) hdiv
  rw [hm,Nat.cast_mul,Nat.cast_mul] at hb
  have hv : ((q:ℤ)+k)*w 1 ≤ (c*(k:ℤ)+1)*w 0 := by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr he)
    linear_combination hb
  exact order_gap hm he hk₁ hk₂ (gaps hs ha hy (h.limit hk₁ hk₂ hx hv) _)
    hf hdeg hk horders

end J2.DoubleTests
