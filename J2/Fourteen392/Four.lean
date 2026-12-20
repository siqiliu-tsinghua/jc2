module

public import J2.Fourteen392.Input
public import J2.Orbit360.Quartic
public import J2.Residue.ChildDelay

/-! # A quadruple point contributes first at row eighteen -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

theorem Column.four (h : Column 91 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hi : i = 16 ∨ i = 18)
    (hv : Value (center z P) (G*(center z Q)^1) 12 1024 i v) :
    v = 0 ↔ i = 16 ∨ (border G).eval 0 = 0 := by
  obtain ⟨U,V,H,a,b,d,e,L,path,g,t,c,s,ho,hl⟩ :=
    h.index.choices hz (h.chart hz (by decide)) (h.parent z) (by decide +kernel)
  have ht : (live 3 4 14 6 2 0 1 4).filter (compatible 3 4 14 91) =
      [⟨1,1,10,5,3,[1]⟩,⟨1,1,10,5,1,[3]⟩,⟨1,1,10,5,0,[3,1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,hw⟩ : a = 1 ∧ b = 1 ∧ d = 10 ∧ e = 5 ∧
      ((col H).rootMultiplicity 0 = 3 ∨ 3 ∈ Opposite.masses L) := by
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
      ⟨rfl,rfl,rfl,rfl,_,hl⟩
    · simp [h₀]
    · simp [hl]
    · simp [hl]
  obtain ⟨w,hw⟩ : ∃ w, (col H).rootMultiplicity w = 3 := by
    rcases hw with h|h
    · exact ⟨0,h⟩
    obtain ⟨w,_,h⟩ := Cluster.realize (s.col_ne t.bp) ho h
    exact ⟨w,h⟩
  obtain ⟨W,hv,hW⟩ := DoubleSix.carry hv (by decide) path
  have hg : Bound (inward 1 1) W (-((↑(1:ℕ):ℤ)*↑(0:ℕ))) := by simpa using nonpos W 1 1
  rcases hi with rfl|rfl
  · have hu := (hv.next_weight (j := 11) (M := 256) (u := 0) (F := 0) (by decide)
      t.ap t.bp t.first t.second hg rfl (by decide)).1
    rw [pow_one] at hu
    refine iff_of_true (g.after_split t c s hu (by decide) ?_) (.inl rfl)
    intro x m hm he
    by_cases hx : x = w
    · subst x
      rw [← he,hw]
      exact .inr ⟨by decide,13,4,by decide +kernel,by decide,rfl,by decide,by decide⟩
    have ha := Cover.two_orders (s.col_ne t.bp) hx
    rw [he,hw,s.degree t.bp] at ha
    rw [show m = 1 by omega]
    exact .inl ⟨by decide,by decide⟩
  have hu := (hv.next_weight (j := 13) (M := 256) (u := 0) (F := 0) (by decide)
    t.ap t.bp t.first t.second hg rfl (by decide)).1
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := s.normalized t
  have hc := Orbit360.isolate_triple (P := focus 1 1 (3*4) U) (Q := focus 1 1 (4*4) V)
    (G := focus 1 1 0 W) (Orbit360.to_focus (g.child t c s w hw (by decide)))
    (g.focus_source t c) hm hd hα hA ((GD.unit_order (s.col_ne t.bp) w).trans hw) hu
  have h₀ : border (focus 1 1 0 W) = C ((border W).eval 0) := by
    simpa only [initialCol,focus,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W t.ap t.bp)
  rw [hc,h₀,eval_C,hW,or_iff_right (by decide)]

end J2.Fourteen392
