module

public import J2.CommonRow.InnerMoment
public import J2.RatioMoment.Balance
import J2.Poles.Angle
import J2.Residue.Passage
import J2.Residue.Single
import J2.Poles.BoxMoment

/-! # Reading an inner moment from the horizontal degree bound -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster PairColumns

variable {K : Type*} [Field K] {P Q U V H Z : Plane K} {z J α β : K} {f : K[X]}
    {m n r s w v a d e k b B D g u l c M i q : ℕ}

/-- A face, its centre at zero and the inward change to a second face. -/
structure Through (r s D c b a B : ℕ) (P Q U V : Plane K) (f : K[X]) : Prop where
  outer : ∃ J, Face r s D c b P Q f J
  link : RatioMoment.Ramified a 1 (r*B) (s*B) P Q U V
  less : B < b
  zero : f.rootMultiplicity 0 = B

variable [CharZero K] [IsAlgClosed K] {T L R : Plane K} {A E N j : ℕ}

omit [IsAlgClosed K] in
theorem through (g : Branch P Q H z (A+b) r s M B w 1 d e k)
    (t : PositiveSide P Q Z r s (A+b) A b M B u 1 l D c)
    (hT : Horizontal P Q T r s A b) (hu : u = 1*w+a) (hd : D = 1*d+a*B)
    (ha : 0 < a) (he : s*D+u = r*D+E) :
    ∃ L R U V J, Face r s d e B U V (GD.unitLeading (col H)) J ∧
      Series P Q L R (r*b) u 1 E ∧
      Through r s D c b a B L R U V (GD.unitLeading (col Z)) := by
  obtain ⟨α,β,J,hα,hβ,hg⟩ := t.coordinates
  obtain ⟨α',β',J',ha',hb',hf⟩ := Cover.face_coordinates g
  have h₁ := inner t.first.bound g.leading_left.bound hu hd hα ha'
  have h₂ := inner t.second.bound g.leading_right.bound hu hd hβ hb'
  obtain ⟨γ,hγ,p⟩ := h₁.link
  obtain ⟨δ,hδ,q⟩ := h₂.link
  refine ⟨_,_,_,_,J',hf,?_,⟨J,hg⟩,?_,?_,(GD.unit_order t.col_ne 0).trans t.col_zero⟩
  · have hs : Series (P^1) (Q^1) (_^1) (_^1) (1*(r*b)) u 1 E :=
      RatioMoment.powers_series (hT.minimal.horizontal hT.left)
      t.first.bound t.second.bound t.vp' hα hβ hg.power_top (n := 1) (p := 1) (e := E)
      (by rw [one_mul]; exact Nat.mul_pos hT.data.left_pos hT.pos) (by simpa using he)
    simp only [one_mul,pow_one] at hs
    intro F W j N hn hr
    exact hs hn hr
  · have hB : 0 < B := lt_of_lt_of_le (by decide) g.edge.height
    refine ⟨ha,by decide,Nat.mul_pos hT.data.left_pos hB,h₁.width,h₂.width,
      γ,δ,hγ,hδ,?_,?_⟩
    · simpa only [columnAt,Nat.cast_one,ramify,zoom,pow_one,pow_zero,one_mul,subst_id,AlgHom.id_apply] using p.symm
    · simpa only [columnAt,Nat.cast_one,ramify,zoom,pow_one,pow_zero,one_mul,subst_id,AlgHom.id_apply] using q.symm
  · rw [t.rise]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos t.vp' t.pos)

namespace Through

variable (h : Through r s D c b a B P Q U V f)
include h

/-- All the other roots stay below the pole bound at this index. -/
theorem select (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D) (hn : k+2*(r*D) < N)
    (hx : AtIndex P (y K^j*Q) (r*b) N k z) :
    Value P (y K^j*Q) (r*B) N k z := by
  obtain ⟨J,g⟩ := h.outer
  obtain ⟨T,R,hw,rfl⟩ := hx
  have hr : 0 < r := by have := g.left; omega
  have hl := h.link.height
  have hh := Nat.mul_lt_mul_of_pos_left h.less hr
  have hd : (border P).natDegree = r*b := by rw [g.first,natDegree_pow,g.degree]
  have hne : border P ≠ 0 := by rw [g.first]; exact pow_ne_zero _ g.monic.ne_zero
  have ht (x : K) : (border T).rootMultiplicity x = r*f.rootMultiplicity x := by
    rw [hw.full_order (by omega) hne hd,g.first,order_pow g.monic.ne_zero]
  have hw' := hw.select_power (z := 0) (by rw [ht,h.zero]) hl hh hn (g.source.multiple _) (by
    intro t hne _
    rw [ht]
    have h₀ := ho t hne
    constructor
    · norm_cast
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left r ((Nat.mul_le_mul_left c h₀).trans hc)
    · have h₁ : (↑(r*D:ℕ):ℤ)+k-↑(s*D:ℕ) ≤ ↑(r*D+k-s*D:ℕ) := by omega
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _)) ?_
      exact_mod_cast (show (r*D+k-s*D)*(r*f.rootMultiplicity t) < r*D by
        rw [mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ h₀).trans_lt hpow) hr))
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw'

theorem earlier (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D) (hn : k+2*(r*D) < N)
    (hk : i+a*(j+s*B) = 1*k+a*(r*B-1)) (hm : a*(r*B)+(a*(j+s*B)+M) ≤ 1*N)
    (h₀ : ∀ i' < i, ∀ z : K, AtIndex U (y K^j*V) (r*B) M i' z → z = 0)
    {k' : ℕ} (ht : k' < k) (hx : AtIndex P (y K^j*Q) (r*b) N k' z) : z = 0 := by
  have hd : (r*D+k'-s*D)*l < D :=
    (Nat.mul_le_mul_right l (by omega : r*D+k'-s*D ≤ r*D+k-s*D)).trans_lt hpow
  have hv := h.select ho hc hd (by omega) hx
  by_cases hh : 1*k'+a*(r*B-1) < a*(j+s*B)
  · apply hv.early h.link.height h.link.ap h.link.bp h.link.left _ hh (by omega)
    apply (((bound_y _ _).pow j).mul h.link.right).mono
    change (j:ℤ)*(-(a:ℤ)) + _ ≤ _
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨γ,hγ,hu⟩ := h.link.descend hv (j := 1*k'+a*(r*B-1)-a*(j+s*B)) (by omega) hm
  exact (mul_eq_zero.mp (h₀ _ (by omega) _ hu)).resolve_left hγ

/-- An estimate on the full horizontal row replaces the level estimate
when the exterior slope is fractional. -/
theorem vanish (hT : Horizontal L R T r s A b) (hc : Centered L R r s A b A)
    (ha : b ≤ A) (ht : Series L R P Q (r*b) u 1 E) (hz : Below L R (r*b) j)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hl : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D) (hn : k+2*(r*D) < N)
    (hk : i+a*(j+s*B) = 1*k+a*(r*B-1)) (hm : a*(r*B)+(a*(j+s*B)+M) ≤ 1*N)
    (he : (E+u*j)*b < k*b+1*((j+1)*A))
    (h₀ : ∀ i' < i, ∀ z : K, AtIndex U (y K^j*V) (r*B) M i' z → z = 0) :
    NullResidue L (y K^j*R) (r*b) ∧ AtIndex U (y K^j*V) (r*B) M i 0 := by
  have hs : Series (L^1) (R^1) P Q (1*(r*b)) u 1 E := by
    rw [pow_one,pow_one,one_mul]
    exact @ht
  have hh : Below (L^1) (R^1) (1*(r*b)) j := by
    rw [pow_one,pow_one,one_mul]
    exact @hz
  have hr := RatioMoment.only hT ha (hT.only_center hc (by omega)) (hT.order_zero hc)
    (by decide) (by decide) hh hs (by decide) (by omega : k < N) he (by
      rw [one_mul]
      intro F W hw
      apply X_pow_dvd_iff.mpr
      intro k' hk'
      rw [slice_coeff]
      exact h.earlier ho hl hpow hn hk hm h₀ hk' ⟨F,W,hw,rfl⟩)
  rw [pow_one,pow_one,one_mul] at hr
  have hv := ht.read hr (by decide) hT.top_orders.1 (by omega : k < N)
  obtain ⟨_,_,hx⟩ := h.link.descend (h.select ho hl hpow hn hv) hk hm
  rw [mul_zero] at hx
  exact ⟨hr,hx⟩

end Through

end J2.CommonRow
