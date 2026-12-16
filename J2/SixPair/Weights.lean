module

public import J2.SixPair.Side
public import J2.Poles.SingleMoment

/-! # A quadratic weight seen from both sides of the crossing -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {j : ℕ}

def probe (a : K) (j : ℕ) := y K^j*quadWeight a

def quad (a : K) := X*(X-C a)

theorem quad_degree (a : K) : (quad a).natDegree = 2 := by
  rw [quad,natDegree_mul X_ne_zero (X_sub_C_ne_zero a),natDegree_X,natDegree_X_sub_C]

theorem probe_diagonal (w : Weight) (h : w 0 = w 1) (a : K) (j : ℕ) :
    Bound w (probe a j) (↑(j+2:ℕ)*w 1) ∧
    faceCol w (↑(j+2:ℕ)*w 1) (probe a j) = X^j*quad a := by
  have hy := MvPolynomial.isWeightedHomogeneous_X K w 1
  have hx : MvPolynomial.IsWeightedHomogeneous w (x K) (w 1) := by
    rw [← h]
    exact MvPolynomial.isWeightedHomogeneous_X K w 0
  have hf : MvPolynomial.IsWeightedHomogeneous w (probe a j) (↑(j+2:ℕ)*w 1) := by
    rw [Nat.cast_add,Nat.cast_ofNat,add_mul,two_mul,← nsmul_eq_mul]
    exact (hy.pow j).mul (hy.mul (hy.sub (hx.C_mul a)))
  exact ⟨bound_of_homogeneous hf,by rw [faceCol,hf.weightedHomogeneousComponent_same]
                                    simp [probe,quadWeight,quad]⟩

theorem probe_outer (j : ℕ) : Level (dir 2 1) (probe (0:K) j) (j+2) := by
  simp only [probe,quadWeight,map_zero,zero_mul,sub_zero,Level,Nat.cast_add,Nat.cast_ofNat,
    add_mul,two_mul]
  have hy := bound_y K (dir 2 1)
  exact (hy.pow j).mul (hy.mul hy)

theorem probe_inner (a : K) (j : ℕ) :
    Bound (inward 1 1) (probe a j) (-((1:ℤ)*↑(j+2:ℕ))) ∧
    initialCol (probe a j) 1 1 (j+2) = X^j*quad a := by
  obtain ⟨hw,hf⟩ := probe_diagonal (inward 1 1) rfl a j
  rw [initialCol]
  simp only [inward_one,Nat.cast_one,mul_neg,mul_one,one_mul] at hw hf ⊢
  exact ⟨hw,by rw [hw.border_reindex]; exact hf⟩

variable [CharZero K] [IsAlgClosed K]

theorem Frame.reverse_zero (h : Frame 1 P Q R f J) (hs : Data.DoubleSide P 28 14 a)
    (hj : j ≤ 4) (g : Table (P^1) (probe a j*Q) W (1*28) (j+2+42) 1) :
    entry W (j+9) (1*28-1) = 0 := by
  obtain ⟨hg,hf⟩ := probe_diagonal (dir 1 1) rfl a j
  have hd : j+9+8+(1*28-1)*1 = (j+2+42)*1 := by omega
  rcases hs with ⟨rfl,hp⟩|⟨ha,h₀,h₁⟩
  · refine h.table.weighted_kill g h.source (by decide) (L := 14) (H := 21) rfl rfl
      (by decide) (a := 1) (b := 2) hg (probe_outer _) hp (by decide) (u := 1) rfl
      (by decide) (by decide) (d := 8) hd (l := 41-j) (by omega) (by decide) (by decide) (k := 0) rfl
      (.inl (by omega))
  refine h.table.weighted_kill g h.source (by decide) (L := 14) (H := 21) rfl rfl
    (by decide) (a := 1) (b := 1) hg hg h.table.first (by decide) (u := 0) rfl
    (by decide) (by decide) (d := 8) hd (l := 8) (by simp) (by decide) (by decide) (k := 14) rfl
    (.inr ⟨by decide,fun z => ?_⟩)
  simp only [dir_one,Nat.cast_one,mul_one] at hf ⊢
  norm_num at hf h₀ h₁ ⊢
  rw [hf]
  by_cases hz : z = 0
  · simp [hz,h₀,quad]
  by_cases hz' : z = a
  · simp [hz',h₁,quad]
  have ht : (faceCol (dir 1 1) 28 P).natDegree = 28 := by
    simpa using (show Level (dir 1 1) P 28 from h.table.first).faceCol_degree
      h.outer.2.vertex (by decide) (by decide)
  have hnz : faceCol (dir 1 1) 28 P ≠ 0 := fun hx => by simp [hx] at ht
  have h₃ := three_orders hnz hz hz' ha.symm
  exact ⟨by omega,fun hx => by omega⟩

theorem Frame.silent (h : Frame 1 P Q R f J) (hs : Data.DoubleSide P 28 14 a)
    (hl : f.rootMultiplicity 1 ≤ 1) (hj : j ≤ 4) :
    Value P (probe a j*Q) 12 64 (j+9) 0 := by
  obtain ⟨W,g⟩ := h.table.power_table (p := 1) (by decide) (by decide) (by decide)
    (show Level (dir 1 (↑(1:ℕ))) (probe a j) (j+2) from (probe_diagonal (dir 1 1) rfl a j).1)
  have hw := h.reverse_zero hs hj g
  have hv := h.toData.single_moment g (by decide) h.zero (by decide) (by decide)
    (fun t ht => by by_cases he : t = 1; exact he ▸ hl; exact h.other t ht he)
    (by decide) (N := 64) (by omega) (by omega) hw
  rwa [pow_one,one_mul] at hv

/-- These are five moments on one fixed pair of terminal polynomials. -/
theorem Frame.moments (h : Frame 1 P Q R f J) (hs : Data.DoubleSide P 28 14 a)
    (hl : f.rootMultiplicity 1 ≤ 1) :
    ∃ (A B : K[X]) (c : K), EndForm 2 3 6 1 A B c J ∧
      ∀ j ≤ 4, ∃ F : K[X], F.degree < 12 ∧ F.coeff 11 = 0 ∧ A ∣ X^j*(quad a*B)-F := by
  obtain ⟨M,hM,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.zero] at hM
  have e : ∀ D : Plane K, center 0 D = D := by intro D; simp [center]
  have t := h.tie h.zero
  have he := t.endForm (h.chart h.zero (by decide)) .refl h.first h.second (h.centered 0)
    hM (d := 1) rfl (by decide) rfl
  simp only [e,Nat.cast_one,one_mul,div_one] at he t
  refine ⟨_,_,_,he,?_⟩
  intro j hj
  obtain ⟨hg,hf⟩ := probe_inner a j
  obtain ⟨hb,hb'⟩ := hg.initial_mul t.second
  obtain ⟨F,hd,hc,hr⟩ := (h.silent hs hl hj).leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) he.da
  rw [hb',hf,mul_assoc] at hr
  exact ⟨F,hd,hc.trans (zero_mul _),hr⟩

end J2.SixPair
