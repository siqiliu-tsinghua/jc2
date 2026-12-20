module

public import J2.FourHundred.QuarticOrbitTip
public import J2.Cluster.Normalized
public import J2.Residue.RootSum
public import J2.MomentOrder.FirstLight
public import J2.Approx.Window
import J2.Residue.ConjugatePair
import J2.Residue.Conjugate

/-! # Resolving moments of the quotient with a squared denominator on a child chart -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

variable {D c e a₁ b₁ : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem squared (h : Source P Q m n c) :
    Moment.Ratio (P^2) Q (2*m) n c := by
  have h' : Moment.Order P Q m n c := by
    obtain ⟨u,hu⟩ := h
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  simpa using (h'.power 1).denominator (by decide : 0 < 2)

theorem weight (h : Moment.Ratio P Q m n c)
    (hv : Value P (G*Q) k N i v) (hk : 0 < k) (hi : i+2*m < N)
    (hc : c*k ≤ m) (hl : ((m:ℤ)+i-n)*k < m) : v = 0 := by
  obtain ⟨B,R,hR,hB,rfl⟩ := hv
  by_contra hn
  exact (not_le_of_gt hl) (Moment.Ratio.weight hR hk hB hi hn (h.multiply G)
    (by exact_mod_cast hc))

structure Layer (P Q : Plane K) (f : K[X]) (k d e : ℕ) : Prop where
  kp : 0 < k
  monic : f.Monic
  degree : f.natDegree = k
  top : ∃ u : K, u ≠ 0 ∧ border (P^2) = C u*f^4
  source : Source P Q (2*d) (5*d) e
  chart : ∀ t : K, ∀ {l : ℕ}, f.rootMultiplicity t = l → d < e*l →
    Chart (center t P) (center t Q) 2 5 d e l

omit [IsAlgClosed K] in
theorem layer (h : Chart P Q 2 5 D c k) (t : Tie P Q 2 5 k a₁ b₁)
    (u : Cut 2 5 D c k a₁ b₁ d e) (s : Split P Q H 2 5 k a₁ b₁) :
    Layer (focus a₁ b₁ (2*k) P) (focus a₁ b₁ (5*k) Q) (GD.unitLeading (col H)) k d e := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  refine ⟨h.kp,hm,hd,⟨α^2,pow_ne_zero 2 hα,?_⟩,h.focus_source t u,?_⟩
  · rw [map_pow,hp,mul_pow,map_pow,← pow_mul]
  · intro z l hz he
    rw [GD.unit_order (s.col_ne t.bp)] at hz
    exact h.child t u s z hz he

omit [CharZero K] in
theorem Layer.sum (h : Layer P Q f k d e) (hi : i < N)
    (hv : AtIndex (P^2) G (4*k) N i v) :
    ∃ w : K → K, (∑ t ∈ f.roots.toFinset, w t) = v ∧
      ∀ t, f.IsRoot t → Value ((center t P)^2) (center t G)
        (4*f.rootMultiplicity t) N i (w t) := by
  obtain ⟨α,hα,ht⟩ := h.top
  simpa only [map_pow] using hv.root_sum ht hα h.monic h.degree (by decide) h.kp hi

omit [CharZero K] [IsAlgClosed K] in
theorem through (t : Tie P Q 2 5 k a₁ b₁) (hk : 0 < k)
    (hv : Value (P^2) (G*Q) (2*(2*k)) N i v) (hn : v ≠ 0)
    (hN : a₁*(2*(2*k))+(a₁*(5*k)+m) ≤ b₁*N) :
    ∃ j W, j+a₁*(5*k) = b₁*i+a₁*(2*(2*k)-1) ∧
      AtIndex (focus a₁ b₁ (2*k) P ^ 2) (W*focus a₁ b₁ (5*k) Q) (4*k) m j v := by
  have u : Value (P^2) (G*Q^1) (2*(2*k)) N i v := by rwa [pow_one]
  obtain ⟨j,W,hj,hw⟩ := u.power_child hn (by omega) t.ap t.bp t.second
    (t.first.inward_power 2) (l:=0) (by simp) (M:=m) (by simpa)
  rw [t.first.focus_power,pow_one,show 2*(2*k) = 4*k by omega] at hw
  exact ⟨j,W,by simpa using hj,hw⟩

omit [CharZero K] [IsAlgClosed K] in
theorem symmetric (h : Bound (inward a₁ 2) P (-((a₁:ℤ)*k)))
    (ha : 2 ∣ a₁+1) (hk : 2 ∣ a₁*k) : mirror (focus a₁ 2 k P) = focus a₁ 2 k P := by
  have hu := h.focus_character_of_dvd (by decide) ha (E:=0) (by simpa) (-1) (by norm_num)
  simpa [dilate,mirror] using hu

omit [IsAlgClosed K] in
theorem Layer.conjugate (h : Layer P Q f (2*k) d e) (hi : i < N) (ho : Odd i) (hn : Even N)
    (hp : mirror (P^2) = P^2) (hq : mirror Q = Q)
    (hz : z ≠ 0) (he : f.rootMultiplicity z = k)
    (hv : AtIndex (P^2) Q (4*(2*k)) N i 0) :
    Value ((center z P)^2) (center z Q) (4*k) N i 0 := by
  obtain ⟨u,hu,ht⟩ := h.top
  have hk := h.kp
  rw [show 4*(2*k) = 4*k+4*k by omega] at hv
  rw [← map_pow]
  exact hv.conjugate (by omega)
    (by rw [ht,natDegree_C_mul hu,natDegree_pow,h.degree]; omega)
    hp hq hz (by rw [ht,rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ h.monic.ne_zero)),rootMultiplicity_C,
        order_pow h.monic.ne_zero,he,zero_add]) hn hi ho

end J2.FourHundred.QuarticOrbit
