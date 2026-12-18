module

public import J2.FiveMixed.Mother
public import J2.Poles.DoubleTerminal
public import J2.Residue.Multiplier
public import J2.Cover.Recover

/-! # The linear moment isolates the double orbit on the fivefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {L : K[X]}

private theorem silentSimple (h : Chart (center z P) (center z Q) 2 3 4 14 1) :
    Silent P (y K*Q) 2 1 256 2 z := by
  intro v hv
  obtain ⟨U,V,path,_,t⟩ := h.forced (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,hw⟩ := path.carry
  exact hw.early hv (by decide) t.ap t.bp t.first t.second (d := 0)
    (by simp) (by decide) (by decide)

private theorem terminalDouble (h : Chart (center z P) (center z Q) 2 3 4 14 2)
    (hz : z ≠ 0) (hv : Vanishes (center z P) (center z (y K*Q)) 4 256 2) : False := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,hw⟩ := path.carry
  have ha : (initialCol U 2 3 4).natDegree = 4 := g.first.column_degree t.ap t.bp t.first
  have hb : (initialCol V 2 3 6).natDegree = 6 := g.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hx := t.end_eqn hj (d := 8) rfl (by decide) rfl
  obtain ⟨A,hA,he,hdiv⟩ := hw.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (W := test 2 3 z u (zoom 2 3 T) (y K)) (by simp)
    (by decide) (by decide) ha
  have he' : border (test 2 3 z u (zoom 2 3 T) (y K)) = C z := by simp [test]
  rw [he'] at hdiv
  apply double_nonzero ha (by rw [natDegree_C_mul hz,hb])
    (fun _ => t.first.initial_gap t.coprime) _ _ _ hA hdiv (he.trans (zero_mul _))
    (J := z*(↑(3:ℕ)*J/↑(8:ℕ)))
  · intro j hj hn
    rw [coeff_C_mul,t.second.initial_gap t.coprime hj hn,mul_zero]
  · rw [derivative_C_mul,map_mul]
    linear_combination C z*hx
  exact mul_ne_zero hz (div_ne_zero (mul_ne_zero (by norm_num) hJ) (by norm_num))

theorem fifthSignal (h : Face 2 3 4 14 16 P Q f J)
    (ho : Orbits f L 5 1) (hl : Opposite.masses L = [2,1])
    (hp : Cover.Character 4 5 3 P) (hq : Cover.Character 4 5 2 Q)
    (hh : AtIndex P (y K*Q) 32 256 2 0) : False := by
  obtain ⟨a,b,t⟩ := FiveMixed.mother h.monic ho hl
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 5)
  have hn : x ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hx; exact t.bn hx.symm
  have heavy (w : K) (hw : w^5 = x^5) : f.rootMultiplicity w = 2 := by
    have hne : w ≠ 0 := fun he => pow_ne_zero 5 hn (by rw [← hw,he,zero_pow (by decide)])
    rw [ho.order hne,hw,hx,t.double]
  have light (w : K) (hw : 0 < f.rootMultiplicity w) (hne : w^5 ≠ x^5) :
      f.rootMultiplicity w = 1 := by
    by_cases h₀ : w = 0
    · rw [h₀,ho.order_zero]
    rw [ho.order h₀] at hw ⊢
    have hm := (GD.root_mem ho.ne).mpr hw
    rw [t.roots,Finset.mem_insert,Finset.mem_singleton] at hm
    rw [hm.resolve_right (by rwa [hx] at hne),t.simple]
  obtain ⟨B,W,hw,he⟩ := hh
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hq' : Cover.Character 4 5 6 (y K*Q) := by simpa using hq.weight (by decide) 1
  have hz := (rootMultiplicity_pos h.monic.ne_zero).mp (by rw [ho.order_zero]; decide :
    0 < f.rootMultiplicity 0)
  refine terminalDouble (h.chart (heavy x rfl) (by decide)) hn
    (Cover.orbit_zero hw hb h.monic h.degree hz (by decide) hp hq' (by decide)
      (a := 4) (by decide) (by decide) (by decide) (by decide) hn (heavy x rfl) heavy ?_ he)
  intro w hw hn
  have ht := light w hw hn
  rw [ht]
  exact silentSimple (h.chart ht (by decide))

end J2.ThreeSixty
