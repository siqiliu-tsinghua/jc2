module

public import J2.EighthRoot360.Terminal

/-! # The index twenty-four in the reversed square moment -/

@[expose] public section
noncomputable section
namespace J2.EighthRoot360
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

theorem simple {α β : K}
    (h : Chart (center z P) (center z Q) 4 5 4 26 1)
    (hp : border P = C α*f^4) (hq : border Q = C β*f^5)
    (hj : localJac (↑(4*4:ℕ)) (↑(5*4:ℕ)) P Q = MvPolynomial.C J*x K^((4+5)*4-26))
    (hz : f.rootMultiplicity z = 1) (hn : 17 ≤ N)
    (hv : Value (center z Q) ((center z P)^2) 5 N 5 v) :
    20*v^2*β^3*(eval z (derivative f))^3 = 9*α^3*(J/11) := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 5) (b := 4) (by decide +kernel) (by decide) (by decide)
  have hj' : localJac (↑(4*4:ℕ)) (↑(5*4:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((4+5)*4-26) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 4) (d := 11) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading
    (by decide) t.ap t.bp t.second t.first (by decide) (by omega) hb
  have h₀ := leading_square (A := initialCol U 5 4 (4*1)) (B := initialCol V 5 4 (5*1))
    ha hb (fun i h₀ h₃ => ?_) (fun i h₁ h₄ => ?_) (J := J/11) ?_ hd hr hdv
  · obtain ⟨ha',hn'⟩ := TwoHundred.simple_top hp hz
    have hb' := (TwoHundred.simple_top hq hz).1
    change (border (center z P)).coeff (4*1) = _ at ha'
    change (border (center z Q)).coeff (5*1) = _ at hb'
    change 20*v^2*(initialCol V 5 4 (5*1)).coeff (5*1)^3 =
      9*(initialCol U 5 4 (4*1)).coeff (4*1)^3*(J/11) at h₀
    rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
      ha',hb'] at h₀
    apply mul_left_cancel₀ (pow_ne_zero 12 hn')
    linear_combination h₀
  · by_cases hi : 4 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi)
    exact t.first.initial_gap t.coprime (by omega) (by omega)
  · by_cases hi : 5 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
    exact t.second.initial_gap t.coprime (by omega) (by omega)
  · norm_num at he
    rw [show 4*(J/11) = 4*J/11 by ring]
    exact he

open scoped Classical in
theorem residue (h : Chart P Q 4 5 8 3 12)
    (t : Tie P Q 4 5 12 7 11) (c : Cut 4 5 8 3 12 7 11 4 26)
    (s : Split P Q H 4 5 12 7 11) (ho : Orbits (GD.unitLeading (col H)) L 11 1)
    (hv : Value Q (P^2) 60 200 24 0) : False := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,β,hβ,hq⟩ := s.normalized t
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t c
  have hh := hv.next_power (j := 5) (M := 160) (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)
  obtain ⟨v,he,hw⟩ := hh.root_sum (r := 5) (m := 12) hq hβ hm hd
    (by decide) (by decide) (by decide)
  let f := GD.unitLeading (col H)
  have hl : L.natDegree ≤ 1 := by have := ho.total; omega
  have hr (z : K) (hz : f.IsRoot z) :
      20*(v z)^2*β^3*(eval z (derivative f))^3 = 9*α^3*(J/11) := by
    have hx := ho.linear_order hl hz
    have hv := hw z hz
    rw [hx,map_pow] at hv
    have hx' : (col H).rootMultiplicity z = 1 := (GD.unit_order (s.col_ne t.bp) z).symm.trans hx
    exact simple (h.child t c s z hx' (by decide)) hp hq hj hx (by decide) hv
  have h₀ : f.IsRoot 0 := (rootMultiplicity_pos hm.ne_zero).mp (by rw [ho.order_zero]; decide)
  have hs := hr 0 h₀
  obtain ⟨h₁,h₂⟩ := ho.derivative_value hl
  have hn := ho.nz
  have hv₀ : v 0 ≠ 0 := by
    intro hz
    rw [hz] at hs
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hα)) (div_ne_zero hJ (by norm_num : (11:K) ≠ 0))
      (hs.symm.trans (by ring))
  refine TwelveOrbit.nonsum (j := 0) (n := 1331) (by rw [Multiset.mem_toFinset,mem_roots hm.ne_zero]; exact h₀)
    (by decide) hv₀ (fun z hz hne => ?_) he
  rw [Multiset.mem_toFinset,mem_roots hm.ne_zero] at hz
  have ht := hr z hz
  rw [h₁] at hs
  rw [h₂ _ hz hne] at ht
  apply mul_left_cancel₀ (show 20*β^3*(L.eval 0)^3 ≠ 0 from mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)) (pow_ne_zero _ hn))
  norm_num at ht ⊢
  linear_combination hs - ht

end J2.EighthRoot360
