module

public import J2.FourLights.Opening
public import J2.GD.Orders
public import J2.GD.Positive.Theta

/-! # The clock of the four simple roots on the slope-one face -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

open GD

def op (g L : K[X]) := 2*(13*(g*L)-GD.radial g*L-3*(g*GD.radial L))

theorem Site.quartic (h : Site P Q f J) (he : f = X^8*g) (hn : g.eval 0 ≠ 0) :
    ∃ L, g.natDegree = 4 ∧ L.natDegree = 3 ∧ op g L = 1 := by
  have hg : g ≠ 0 := fun hz => hn (by rw [hz,eval_zero])
  have hx := mul_ne_zero X_ne_zero hg
  have hd := h.degree
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hg,natDegree_X_pow] at hd
  obtain ⟨S,hS⟩ := h.clock
  have hv : X*g ∣ S := by
    apply GD.dvd_of_orders hx
    intro z
    by_cases hz : z = 0
    · subst z
      rw [rootMultiplicity_mul hx,rootMultiplicity_eq_zero (p := g) hn,add_zero]
      have hs := (rootMultiplicity_pos hS.nonzero).mpr (hS.at_root
        ((rootMultiplicity_pos hS.nz).mp (by rw [h.root];decide : 0 < f.rootMultiplicity 0))).1
      exact (order_le_degree X 0).trans (by rw [natDegree_X];exact hs)
    have ht := h.lights z hz
    have h₀ := rootMultiplicity_eq_zero (p := (X:K[X])) (by simp [IsRoot,hz] : ¬ IsRoot X z)
    rw [rootMultiplicity_mul hx,h₀,zero_add]
    have ho : f.rootMultiplicity z = g.rootMultiplicity z := by
      rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg),
        order_pow X_ne_zero,h₀,mul_zero,zero_add]
    rw [← ho]
    by_cases hv : f.rootMultiplicity z = 0
    · simp [hv]
    exact ht.trans ((rootMultiplicity_pos hS.nonzero).mpr
      (hS.at_root ((rootMultiplicity_pos hS.nz).mp (by omega : 0 < f.rootMultiplicity z))).1)
  obtain ⟨L,hl⟩ := hv
  have hL : L ≠ 0 := fun hh => hS.nonzero (by rw [hl,hh,mul_zero])
  have hw : S.natDegree = 1+g.natDegree+L.natDegree := by
    rw [hl,natDegree_mul hx hL,natDegree_mul X_ne_zero hg,natDegree_X]
  have ht := hS.degree (by rw [h.degree];decide) (by omega)
  rw [h.degree] at ht
  refine ⟨L,by omega,by omega,?_⟩
  apply mul_right_cancel₀ hS.nz
  have hc := hS.eqn
  rw [he,hl,derivative_mul,derivative_mul,derivative_mul,derivative_X,derivative_pow] at hc
  norm_num [map_ofNat] at hc
  rw [he,op,GD.radial,GD.radial]
  linear_combination hc

omit [CharZero K] [IsAlgClosed K] in
theorem row (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

omit [IsAlgClosed K] in
theorem slope (hd : g.natDegree = 4) (hl : L.natDegree = 3) (hc : op g L = 1) :
    g.coeff 1 ≠ 0 := by
  intro hz
  have h₄ : g.coeff 4 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))
  have h₃ : L.coeff 3 ≠ 0 := by
    rw [← hl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree))
  have ht (n : ℕ) := congrArg (fun T : K[X] => T.coeff n) hc
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  have h4 := ht 4
  have h5 := ht 5
  have hG4 := coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 4)
  have hG5 := coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 5)
  have hj5 := coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 5)
  simp only [op,coeff_ofNat_mul,coeff_sub] at h0 h1 h2 h3 h4 h5
  norm_num [coeff_one,row,Finset.sum_range_succ,GD.radial_coeff,hz,hG4,hG5,hj5] at h0 h1 h2 h3 h4 h5
  have ha : g.coeff 0 ≠ 0 := by intro e; simp [e] at h0
  have hb : L.coeff 0 ≠ 0 := by intro e; simp [e] at h0
  have hG1 : L.coeff 1 = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination h1/10
  rw [hG1] at h3 h4 h5
  have hJ2 : g.coeff 2 ≠ 0 := by
    intro e
    apply mul_ne_zero h₄ hb
    rw [e] at h4
    linear_combination h4/9
  have hJ3 : g.coeff 3 ≠ 0 := by
    intro e
    apply mul_ne_zero ha h₃
    rw [e] at h3
    linear_combination h3/4
  apply mul_ne_zero (mul_ne_zero hJ2 hJ3) hb
  linear_combination (7*g.coeff 2*h3 + 8*g.coeff 3*h2 - 14*g.coeff 0*h5)/158

end J2.FourLights
