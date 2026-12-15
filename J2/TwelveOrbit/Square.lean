module

public import J2.OneThirtyTwo.Terminal
public import J2.TwoHundred.Contribution
public import J2.Residue.RootSum
public import J2.Poles.LinearOrbit
public import J2.Cluster.Normalized

/-! # The square of each simple terminal residue and its sign on the elevenfold orbit -/

@[expose] public section
noncomputable section
namespace J2.TwelveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem signed {ι : Type*} (s : Finset ι) (v : ι → K) (a : K)
    (h : ∀ j ∈ s, (v j)^2 = a^2) : ∃ m : ℤ, ∑ j ∈ s, v j = m*a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s hn ih =>
    obtain ⟨m,hm⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hn,hm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h j (Finset.mem_insert_self _ _)) with he|he
    · exact ⟨m+1,by rw [he]; push_cast; ring⟩
    exact ⟨m-1,by rw [he]; push_cast; ring⟩

omit [IsAlgClosed K] in
theorem nonsum {ι : Type*} {s : Finset ι} {j : ι} {v : ι → K}
    (hj : j ∈ s) (hn : 0 < n) (hv : v j ≠ 0)
    (he : ∀ i ∈ s, i ≠ j → (v j)^2 = -(n:K)*(v i)^2) : ∑ i ∈ s, v i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s _ hj]
  by_cases hh : (s.erase j).Nonempty
  · obtain ⟨i,hi⟩ := hh
    have ht (l) (hl : l ∈ s.erase j) := he l (Finset.mem_erase.mp hl).2 (Finset.mem_erase.mp hl).1
    obtain ⟨m,hm⟩ := signed (s.erase j) v (v i) (fun l hl =>
      mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) ((ht l hl).symm.trans (ht i hi)))
    rw [hm]
    intro h
    have hv' : v i ≠ 0 := by
      intro hz
      exact pow_ne_zero 2 hv ((ht i hi).trans (by rw [hz]; ring))
    have ho : ((m:K)^2+n) ≠ 0 := by
      exact_mod_cast (show m^2+(n:ℤ) ≠ 0 from (by positivity : 0 < m^2+(n:ℤ)).ne')
    apply mul_ne_zero ho (pow_ne_zero 2 hv')
    linear_combination ht i hi - (v j - m*v i)*h
  simpa [Finset.not_nonempty_iff_eq_empty.mp hh] using hv

theorem simple {α β : K}
    (h : Chart (center z P) (center z Q) 3 4 4 26 1)
    (hp : border P = C α*f^3) (hq : border Q = C β*f^4)
    (hj : localJac (↑(3*4:ℕ)) (↑(4*4:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*4-26))
    (hz : f.rootMultiplicity z = 1) (hn : 4 ≤ N)
    (hv : Value (center z Q) ((center z P)^2) 4 N 1 v) :
    3*v^2*β^3*(eval z (derivative f))^3 = α^3*(J/11) := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 1) (b := 3) (by decide +kernel) (by decide) (by decide)
  have hj' : localJac (↑(3*4:ℕ)) (↑(4*4:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((3+4)*4-26) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 4) (d := 11) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading
    (by decide) t.ap t.bp t.second t.first (by decide) (by omega) hb
  have h₀ := OneThirtyTwo.leading_square (A := initialCol U 1 3 (3*1)) (B := initialCol V 1 3 (4*1))
    ha hb (fun i h₀ h₃ => ?_) (fun i h₁ h₄ => ?_) (J := J/11) ?_ hd hr hdv
  · obtain ⟨ha',hn'⟩ := TwoHundred.simple_top hp hz
    have hb' := (TwoHundred.simple_top hq hz).1
    change (border (center z P)).coeff (3*1) = _ at ha'
    change (border (center z Q)).coeff (4*1) = _ at hb'
    change 3*v^2*(initialCol V 1 3 (4*1)).coeff (4*1)^3 =
      (initialCol U 1 3 (3*1)).coeff (3*1)^3*(J/11) at h₀
    rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
      ha',hb'] at h₀
    apply mul_left_cancel₀ (pow_ne_zero 9 hn')
    linear_combination h₀
  · by_cases hi : 3 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi)
    exact t.first.initial_gap t.coprime (by omega) (by omega)
  · by_cases hi : 4 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
    exact t.second.initial_gap t.coprime (by omega) (by omega)
  · norm_num at he
    rw [show 3*(J/11) = 3*J/11 by ring]
    exact he

open scoped Classical in
theorem residue (h : Chart P Q 3 4 8 3 12)
    (t : Tie P Q 3 4 12 7 11) (c : Cut 3 4 8 3 12 7 11 4 26)
    (s : Split P Q H 3 4 12 7 11) (ho : Orbits (GD.unitLeading (col H)) L 11 1)
    (hv : Value Q (P^2) 48 200 16 0) : False := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,β,hβ,hq⟩ := s.normalized t
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t c
  have hh := hv.next_power (j := 1) (M := 160) (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)
  obtain ⟨v,he,hw⟩ := hh.root_sum (r := 4) (m := 12) hq hβ hm hd
    (by decide) (by decide) (by decide)
  let f := GD.unitLeading (col H)
  have hl : L.natDegree ≤ 1 := by have := ho.total; omega
  have hr (z : K) (hz : f.IsRoot z) :
      3*(v z)^2*β^3*(eval z (derivative f))^3 = α^3*(J/11) := by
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
    exact mul_ne_zero (pow_ne_zero 3 hα) (div_ne_zero hJ (by norm_num : (11:K) ≠ 0))
      (hs.symm.trans (by ring))
  refine nonsum (j := 0) (n := 1331) (by rw [Multiset.mem_toFinset,mem_roots hm.ne_zero]; exact h₀)
    (by decide) hv₀ (fun z hz hne => ?_) he
  rw [Multiset.mem_toFinset,mem_roots hm.ne_zero] at hz
  have ht := hr z hz
  rw [h₁] at hs
  rw [h₂ _ hz hne] at ht
  apply mul_left_cancel₀ (show 3*β^3*(L.eval 0)^3 ≠ 0 from mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)) (pow_ne_zero _ hn))
  norm_num at ht ⊢
  linear_combination hs - ht

end J2.TwelveOrbit
