module

public import J2.Orbit360.Weights
public import J2.Orbit360.Visible

/-! # An isolating quadratic weight for the fourfold orbit -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

theorem isolate_triple (hc : Chart (center z P) (center z Q) 3 4 10 5 3)
    (hs : Source P Q (3*10) (4*10) (↑(5:ℕ)))
    (hm : f.Monic) (hd : f.natDegree = 4) (hα : a ≠ 0)
    (hA : border P = C a*f^3) (ho : f.rootMultiplicity z = 3)
    (hv : AtIndex P (G*Q^1) 12 256 13 v) :
    v = 0 ↔ (border G).eval z = 0 := by
  obtain ⟨B,R,hb,hr⟩ := hv
  have he := hb.border_of_degree (by decide) (hm.pow 3) (by rw [natDegree_pow,hd]) hα hA
  have hx : PowerSource P (G*Q^1) 30 40 5 := ⟨Q,40,1,dvd_mul_left _ _,rfl,hs⟩
  have hu := hb.select_power (i := 13) (show (border B).rootMultiplicity z = 9 by
    rw [he,order_pow hm.ne_zero,ho]) (by decide) (by decide) (by decide) hx (by
      intro w hw _
      have := Cover.two_orders hm.ne_zero hw
      rw [he,order_pow hm.ne_zero]
      norm_num
      omega)
  rw [hr,map_mul,map_pow] at hu
  have ht := detect (G := center z G) (i := 13) (N := 256) (v := v)
    triple hc (by decide) (by decide +kernel)
    (a := 13) (by decide) rfl (d := 1) rfl (by decide) rfl (by decide)
    (by rw [pow_one]; exact hu)
  rwa [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at ht

omit [CharZero K] [IsAlgClosed K] in
theorem to_focus {x y : ℕ}
    (h : Chart (centerFace (inward x y) (-((x:ℤ)*(m:ℕ))) 1 z P)
      (centerFace (inward x y) (-((x:ℤ)*(n:ℕ))) 1 z Q) r s D c k) :
    Chart (center z (focus x y m P)) (center z (focus x y n Q)) r s D c k := h

theorem at_zoom (g : Chart U V 3 4 18 7 4) (t : Tie U V 3 4 4 2 1)
    (c : Cut 3 4 18 7 4 2 1 10 5) (s : Split U V H 3 4 4 2 1)
    (hz : (col H).rootMultiplicity z = 3)
    (hu : AtIndex (focus 2 1 (3*4) U)
      (focus 2 1 0 G*(focus 2 1 (4*4) V)^1) 12 256 13 v) :
    v = 0 ↔ (border (focus 2 1 0 G)).eval z = 0 := by
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := s.normalized t
  have ho := (GD.unit_order (s.col_ne t.bp) z).trans hz
  exact isolate_triple (P := focus 2 1 (3*4) U) (Q := focus 2 1 (4*4) V)
    (f := GD.unitLeading (col H)) (a := α) (z := z) (v := v) (G := focus 2 1 0 G)
    (to_focus (g.child t c s z hz (by decide))) (g.focus_source t c) hm hd hα hA ho hu

open Opposite in
theorem quartic (h : Chart P Q 3 4 18 7 4) (hn : Parent P 3 18 2)
    (hv : Value P (G*Q^1) 12 1024 23 v) :
    v = 0 ↔ (border G).eval 0 = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 3 4 18 7 2 0 1 4 =
      [⟨2,1,10,5,3,[1]⟩,⟨2,1,10,5,1,[3]⟩,⟨2,1,10,5,0,[3,1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,hz⟩ : a = 2 ∧ b = 1 ∧ d = 10 ∧ e = 5 ∧
      ((col H).rootMultiplicity 0 = 3 ∨ 3 ∈ masses L) := by
    rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
      ⟨rfl,rfl,rfl,rfl,_,hl⟩
    · simp [h₀]
    · simp [hl]
    · simp [hl]
  obtain ⟨z,hz⟩ : ∃ z, (col H).rootMultiplicity z = 3 := by
    rcases hz with h|h
    · exact ⟨0,h⟩
    obtain ⟨z,_,h⟩ := Cluster.realize (s.col_ne t.bp) ho h
    exact ⟨z,h⟩
  obtain ⟨W,hw,hW⟩ := DoubleSix.carry hv (by decide) path
  have hg : Bound (inward 2 1) W (-((↑(2:ℕ):ℤ)*↑(0:ℕ))) := by simpa using nonpos W 2 1
  have hu := (hw.next_weight (j := 13) (M := 256) (u := 0) (F := 0) (by decide)
    t.ap t.bp t.first t.second hg rfl (by decide)).1
  have h₀ : border (focus 2 1 0 W) = C ((border W).eval 0) := by
    simpa only [initialCol,focus,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W t.ap t.bp)
  rw [at_zoom g t c s hz hu,h₀,eval_C,hW]

theorem Mother.see (h : Mother 4 P Q f J z) (ht : f.rootMultiplicity t = 4)
    (hv : Value (center t (P^1)) (center t (G*Q^1)) 12 1024 23 v) :
    v = 0 ↔ (border G).eval t = 0 := by
  rw [pow_one P,map_mul,map_pow] at hv
  rw [quartic (h.chart ht (by decide)) (h.index t) hv,
    border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]

open DoubleSix in
theorem track79 (g : Routed P Q H z 3 4 72 18 72 18 9 2 18 7 4 ⟨72,18,[]⟩) : False := by
  obtain ⟨U,V,J,t,h,hp,hq⟩ := input g (by decide)
  obtain ⟨w,hw,hh⟩ := h.light
  have hg : WeightTest (y K^2-MvPolynomial.C w) 2 :=
    WeightTest.Y.sqr.sub (WeightTest.const _) (by decide) (by decide)
  have hv := h.vanish hp hq hg (by decide) (p := 1) (q := 1) (i := 23) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by
      intro _ u hu hr v hv
      have hu' := (hh u hu).resolve_left (by omega)
      rw [h.see hr hv,map_sub,map_pow,border_y,border_C,eval_sub,eval_pow,eval_X,eval_C,
        hu'.2.2,sub_self])
  have he := (h.see (h.heavy _ rfl) hv).mp rfl
  rw [map_sub,map_pow,border_y,border_C,eval_sub,eval_pow,eval_X,eval_C] at he
  exact hw (sub_eq_zero.mp he).symm

end J2.Orbit360
