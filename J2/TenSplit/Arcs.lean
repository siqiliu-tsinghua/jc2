module

public import J2.CommonRow.Arc
public import J2.Differential.Transverse
public import J2.Pivot.Chart

/-! # Integral arcs at the two light centres -/

@[expose] public section
noncomputable section
namespace J2.TenSplit
open Polynomial Residue Poles Cluster CommonRow Differential

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z w J : K} {f g h : K[X]} {n : ℕ}

theorem origin (h : Face 3 5 16 3 16 P Q f J)
    (hi : Index 3 5 16 125 P Q f 104) (h₀ : f.rootMultiplicity 0 = 4) :
    ∃ p : K[X], p.eval 0 = 0 ∧ Light.Deep 4 48 (translateY p P) ∧
      Light.Deep 4 80 (translateY p Q) := by
  apply hi.light_arc (by decide) h h₀ (by decide) rfl (by decide)
  intro a b m t hb hgt hlt hm hm' hd ht hle he hv
  have ht' : 6 ≤ t := by omega
  have := (Nat.mul_le_mul_left b ht').trans hle
  obtain rfl : m = 6 := by omega
  obtain rfl : b = 2 := by omega
  obtain rfl : a = 7 := by omega
  exact absurd hv (by decide)

theorem double (h : Face 3 5 16 3 16 P Q f J)
    (hi : Index 3 5 16 125 P Q f 104) (hw : f.rootMultiplicity w = 2) :
    ∃ p : K[X], p.eval 0 = w ∧ Light.Deep 8 48 (translateY p P) ∧
      Light.Deep 8 80 (translateY p Q) := by
  apply hi.light_arc (by decide) h hw (by decide) rfl (by decide)
  intro a b m t hb hgt hlt hm hm' hd
  omega

theorem at_arc_lift {p : K[X]} {m a : ℕ}
    (hp : p.eval 0 = z) (hs : Starts (translateY p P) (3*m)) (hm : 0 < m)
    (hb : Bound (inward a 1) (translateY p P) (-((a:ℤ)*↑(3*m:ℕ))))
    (he : a*m = 16) (hi : n ≤ 16) (hr : PowerRow 3 P n g) : 2*m ≤ g.rootMultiplicity z := by
  obtain ⟨T,U,ht,rfl⟩ := hr.repr
  have h' : PowerRow 3 (translateY p P) n ((border U).comp (X+C z)) := by
    refine ⟨hr.pos,mt comp_X_add_C_eq_zero_iff.mp hr.nz,translateY p T,translateY p U,?_,?_⟩
    · rw [← map_pow,← map_sub,ht,map_mul,map_pow,translateY,subst_x]
    rw [translateY,border_subst,map_add,border_y,border_along,hp]
  have := h'.initial_order (a := a) (b := 1) (m := m) (by decide) hm hs hb (by decide)
  rw [rootMultiplicity_eq_natTrailingDegree]
  rcases this with h|h
  · exact h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_right (he.symm ▸ (by decide : 0 < 16) : 0 < a*m))
  rw [show a*(3*m) = 3*(a*m) by ring,he] at h
  rw [show a*(2*m) = 2*(a*m) by ring,he]
  omega

omit [IsAlgClosed K] in
theorem speed {U V S : Plane K} (hu : (border U).natDegree = 6)
    (hv : (border V).natDegree = 10) (he : localJac 0 0 U V = MvPolynomial.C J*x K^5)
    (hs : First (localJac 0 0 U S) 1 h) : 2 ≤ h.natDegree := by
  have hj : x K^3 ∣ jac U V := by
    rw [Pivot.ordinary (n := 4) he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
  obtain ⟨W,hw,rfl⟩ := hs.eq
  have ht : jac U S = -W := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0:Fin 2) : x K ≠ 0)
    simp only [localJac,radial,jac,Int.cast_zero,pow_one] at hw ⊢
    linear_combination -hw
  have h₁ : border (jac U S) = -border W := by rw [ht,map_neg]
  have hh := transverse hu hv hj (S := S) (by rw [h₁]; exact neg_ne_zero.mpr hs.ne)
  rwa [h₁,natDegree_neg] at hh

theorem double_order {p : K[X]} (h : Face 3 5 16 3 16 P Q f J)
    (hw : f.rootMultiplicity w = 2) (he : p.eval 0 = w)
    (hp : Light.Deep 8 48 (translateY p P)) (hq : Light.Deep 8 80 (translateY p Q))
    (hd : x K^17 ∣ P-T^3) (hs : First (localJac 48 16 P T) n g) :
    57 ≤ n+8*g.rootMultiplicity w ∧ (n+8*g.rootMultiplicity w = 57 → 2 ≤ g.rootMultiplicity w) := by
  have hu := arc_starts h.first h.monic.ne_zero hw he
  have hv := arc_starts h.second h.monic.ne_zero hw he
  have hh := at_arc_power hd p
  have ht := (starts_pow hu hh.choose_spec (by decide) (by decide)).power_bound
    hu (by decide) h.left (a := 8) (b := 1) hp hh (by decide) (by decide)
  have hl := at_arc he hs
  obtain ⟨u,L,hr,h₁,h₂,_⟩ := focus_bracket (r := 3) (m := 2) (a := 8) (b := 1)
    hp ht (by decide) (by decide) (by decide) hl (A := 0) (B := 0) (by decide) (by decide)
  have hn := hr.pos (by simp [border_localJac])
  rw [rootMultiplicity_eq_natTrailingDegree]
  refine ⟨by omega,fun hz => ?_⟩
  obtain rfl : u = 1 := by omega
  have hj : localJac 48 80 (translateY p P) (translateY p Q) = MvPolynomial.C J*x K^125 := by
    rw [translateY,localJac_subst_y]
    have hj := h.equation
    norm_num at hj
    rw [hj]
    simp [along_dy,y]
  have h₀ : localJac 0 0 (focus 8 1 6 (translateY p P)) (focus 8 1 10 (translateY p Q)) =
      MvPolynomial.C J*x K^5 := by
    have hy := inward_source (a := 8) (b := 1) hp hq hj
    norm_num at hy
    exact hy
  have hdg := speed (hu.column_degree (a := 8) (b := 1) (by decide) (by decide) hp)
    (hv.column_degree (a := 8) (b := 1) (by decide) (by decide) hq) h₀ hr
  omega

end J2.TenSplit
