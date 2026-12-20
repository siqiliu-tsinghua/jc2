module

public import J2.FourHundred.FifteenThreeDouble
public import J2.Cluster.Normalized
public import J2.Cluster.Forced
public import J2.Residue.SwitchedDelay
public import J2.Approx.Row
public import J2.Cover.Orbit
public import J2.Residue.RootSum
public import J2.MomentOrder.FirstLight

/-! # The second face with multiplicities twelve or seven -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}


structure Sheet (P Q : Plane K) (f : K[X]) (c : ℕ) : Prop where
  monic : f.Monic
  degree : f.natDegree = 15
  left : ∃ a, a ≠ 0 ∧ border P = C a*f^3
  right : ∃ b, b ≠ 0 ∧ border Q = C b*f^5
  jac : ∃ J : K, J ≠ 0 ∧ localJac (↑(3*5:ℕ)) (↑(5*5:ℕ)) P Q = MvPolynomial.C J*x K^((3+5)*5-c)
  source : Source P Q (3*5) (5*5) c
  chart : ∀ z : K, ∀ {k : ℕ}, f.rootMultiplicity z = k → 5 < c*k →
    Chart (center z P) (center z Q) 3 5 5 c k

omit [IsAlgClosed K] in
theorem sheet {r s c : ℕ} (g : Chart P Q 3 5 20 3 15) (t : Tie P Q 3 5 15 r s)
    (u : Cut 3 5 20 3 15 r s 5 c) (h : Split P Q H 3 5 15 r s) :
    Sheet (focus r s (3*15) P) (focus r s (5*15) Q) (GD.unitLeading (col H)) c := by
  obtain ⟨hm,hd,hp,hq⟩ := h.normalized t
  refine ⟨hm,hd,hp,hq,Cluster.source g t u,g.focus_source t u,?_⟩
  intro z k hz he
  rw [GD.unit_order (h.col_ne t.bp)] at hz
  exact g.child t u h z hz he

theorem Sheet.not_two (h : Sheet P Q f 2) (z : K) : f.rootMultiplicity z ≠ 2 := by
  intro he
  obtain ⟨a,ha,hp⟩ := h.left
  obtain ⟨b,hb,hq⟩ := h.right
  obtain ⟨J,hn,hj⟩ := h.jac
  have hs {U : Plane K} {v : K} {d : ℕ} (hv : v ≠ 0) (hu : border U = C v*f^d) :
      Starts (center z U) (d*2) := by
    have ht := mul_ne_zero (C_ne_zero.mpr hv) (pow_ne_zero d h.monic.ne_zero)
    apply row_center_starts (hu.trans_ne ht)
    rw [hu,rootMultiplicity_mul ht,rootMultiplicity_C,zero_add,order_pow h.monic.ne_zero,he]
  change localJac 15 25 P Q = MvPolynomial.C J*x K^38 at hj
  refine no_double (hs ha hp) (hs hb hq) ?_ hn
  rw [center,localJac_subst_y,hj,map_mul,subst_C,map_pow,subst_x]
  simp [y]

omit [CharZero K] in
theorem Sheet.sum (h : Sheet P Q f k) (hi : i < N)
    (hv : AtIndex Q G 75 N i v) :
    ∃ W : K → K, (∑ z ∈ f.roots.toFinset, W z) = v ∧
      ∀ z, f.IsRoot z → Value (center z Q) (center z G)
        (5*f.rootMultiplicity z) N i (W z) := by
  obtain ⟨b,hb,hq⟩ := h.right
  exact hv.root_sum hq hb h.monic h.degree (by decide) (by decide) hi

end J2.FourHundred.FifteenThree
