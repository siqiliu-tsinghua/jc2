module

public import J2.Eighteen.Satellite
public import J2.Poles.Factors
public import J2.Residue.Conjugate
public import J2.TwinNine.Split

/-! # The nonzero residue on either ninefold child of the half-integral split -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
theorem eight (h : Chart P Q 2 3 30 5 9) (t : Tie P Q 2 3 9 3 1)
    (u : Cut 2 3 30 5 9 3 1 3 2) (s : Split P Q H 2 3 9 3 1)
    (ha : (col H).rootMultiplicity a = 8) (hb : (col H).rootMultiplicity b = 1)
    (hv : Value P Q 18 180 33 0) : False := by
  have hw := hv.next (by decide) t.ap t.bp t.first t.second (j := 3) (M := 30)
    (by decide) (by decide)
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  have hn := s.col_ne t.bp
  rw [pair_roots (m := 8) (n := 1) hm hd ((GD.unit_order hn a).trans ha)
    ((GD.unit_order hn b).trans hb) (by rintro rfl; omega),mul_pow,← pow_mul,← pow_mul] at hp
  obtain ⟨B,R,hr,he,hz⟩ := hw.only (k := 16) (l := 2) (by decide) (by decide)
    (by decide) hα (show a ≠ b by rintro rfl; omega) hp (h.focus_source t u).single
    (by decide) (by decide)
  have hc := h.child t u s a ha (by decide)
  obtain ⟨J,hJ,hj⟩ := hc.equation
  exact OneFortyFour.strong hc hj hJ hr he hz

theorem five (h : Chart P Q 2 3 30 5 9) (t : Tie P Q 2 3 9 13 4)
    (u : Cut 2 3 30 5 9 13 4 3 7) (s : Split P Q H 2 3 9 13 4)
    (hz : (col H).rootMultiplicity 0 = 5) (hv : Value P Q 18 180 33 0) : False := by
  exact satellite h t u s rfl (by decide) hz
    (fun h₅ hv => five_nonzero h₅ hv (by decide))
    (fun h₁ hv => one_zero h₁ hv (by decide))
    (hv.next (by decide) t.ap t.bp t.first t.second (by decide) (by decide))

open Opposite

theorem nine (h : Chart P Q 2 3 30 5 9) (hv : Value P Q 18 180 33 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,hend|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c hend (grid_one _) (grid_one _)) (by decide +kernel)
  have hp : Parent U 2 30 30 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split g hp (grid_one _) (grid_one _) t c hlt s hm
  rw [TwinNine.choices] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  have hn := s.col_ne t.bp
  have hw := hv.shifts (by decide) path
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hL⟩|⟨rfl,rfl,rfl,rfl,h₀,hL⟩|
    ⟨rfl,rfl,rfl,rfl,_,hL⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize hn ho (show 1 ∈ masses L by simp [hL])
    exact eight g t c s h₀ hx hw
  · obtain ⟨x,_,hx⟩ := Cluster.realize hn ho (show 8 ∈ masses L by simp [hL])
    exact eight g t c s hx h₀ hw
  · obtain ⟨x,_,hx⟩ := Cluster.realize hn ho (show 8 ∈ masses L by simp [hL])
    obtain ⟨y,_,hy⟩ := Cluster.realize hn ho (show 1 ∈ masses L by simp [hL])
    exact eight g t c s hx hy hw
  exact five g t c s h₀ hw

theorem half (h : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 1 2)
    (u : Cut 2 3 24 3 18 1 2 30 5) (s : Split P Q H 2 3 18 1 2)
    (hz : z ≠ 0) (ho : (col H).rootMultiplicity z = 9)
    (hv : Value P Q 36 300 26 0) : False := by
  have hw := hv.next (by decide) t.ap t.bp t.first t.second (j := 33) (M := 180)
    (by decide) (by decide)
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  apply nine (h.child t u s z ho (by decide))
  apply hw.conjugate (by decide) _ (mirror_even t.first (by decide) (by decide) (by decide))
    (mirror_even t.second (by decide) (by decide) (by decide)) hz _ (by decide) (by decide) (by decide)
  · rw [hp,natDegree_C_mul hα,natDegree_pow,hd]
  rw [hp,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hm.ne_zero)),
    rootMultiplicity_C,order_pow hm.ne_zero,GD.unit_order (s.col_ne t.bp),ho]

end J2.Eighteen
