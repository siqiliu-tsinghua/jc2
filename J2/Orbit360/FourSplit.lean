module

public import J2.Orbit360.TripleMoment
public import J2.Orbit360.Mother

/-! # The integral split into a triple and a simple point -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


namespace FourTwoFive
variable [CharZero K] [IsAlgClosed K]
open Opposite

theorem transfer_value (h : Chart (center z P) (center z Q) 2 5 8 4 3)
    (hs : Source P Q 16 40 4) (hm : f.Monic) (hd : f.natDegree = 4)
    (hz : f.rootMultiplicity z = 3) (ha : a ≠ 0) (hp : border P = C a*f^2)
    (hv : AtIndex P (G*Q) 8 128 26 v) :
    v = 0 ↔ (border G).eval z = 0 := by
  obtain ⟨B,R,hB,hR⟩ := hv
  have hb := hB.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hz' : (border B).rootMultiplicity z = 6 := by rw [hb,order_pow hm.ne_zero,hz]
  have hw : PowerSource P (G*Q) 16 40 4 :=
    ⟨Q,40,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,hs⟩
  have hr := hB.select_power hz' (by decide) (by decide)
    (by decide : 26+2*16 < 128) hw (by
      intro y hy _
      rw [hb,order_pow hm.ne_zero]
      have hh := Cover.two_orders hm.ne_zero hy
      rw [hd,hz] at hh
      constructor <;> omega)
  rw [hR] at hr
  exact read h hr

omit [CharZero K] [IsAlgClosed K] in
theorem through (t : Tie P Q 2 5 4 1 1)
    (hv : Value P (G*Q) 8 256 39 v) :
    AtIndex (focus 1 1 (2*4) P) (zoom 1 1 G*focus 1 1 (5*4) Q) (2*4) 128 26 v := by
  have hv' : Value P (G*Q^1) (2*4) 256 39 v := by simpa only [pow_one]
  have hit := DoubleSix.focus_value hv' (by decide) t.ap t.bp t.first t.second
    (d := 0) (R := zoom 1 1 G) (j := 26) (M := 128)
    (by rw [pow_zero,one_mul]) (by decide) (by decide)
  simpa only [pow_one] using hit

omit [IsAlgClosed K] in
theorem nextChart (h : Chart P Q 2 5 12 5 4) (t : Tie P Q 2 5 4 1 1)
    (c : Cut 2 5 12 5 4 1 1 8 4) (s : Split P Q H 2 5 4 1 1)
    (hz : (col H).rootMultiplicity z = 3) :
    Chart (center z (focus 1 1 (2*4) P)) (center z (focus 1 1 (5*4) Q)) 2 5 8 4 3 :=
  h.child t c s z hz (by decide)

theorem at_split (h : Chart P Q 2 5 12 5 4) (t : Tie P Q 2 5 4 1 1)
    (c : Cut 2 5 12 5 4 1 1 8 4) (s : Split P Q H 2 5 4 1 1)
    (hz : (col H).rootMultiplicity z = 3)
    (hv : Value P (G*Q) 8 256 39 v) :
    v = 0 ↔ (border G).eval 0 = 0 := by
  have hit := through t hv
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  have hc := nextChart h t c s hz
  have hs := h.focus_source t c
  norm_num only [Nat.cast_ofNat,Nat.reduceMul] at hs
  have he := transfer_value (G := zoom 1 1 G) hc hs hm hd
    ((GD.unit_order (s.col_ne t.bp) z).trans hz) hα hp hit
  exact he.trans (by rw [zoom_border t.ap t.bp,eval_C])

theorem four (h : Chart (center z P) (center z Q) 2 5 12 5 4)
    (hp : Parent (center z P) 2 12 2)
    (hv : Value (center z P) (center z (G*Q)) 8 256 39 v) :
    v = 0 ↔ (border G).eval z = 0 := by
  obtain ⟨U,V,i,j,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have hal : (live 2 5 12 5 2 0 1 4).all (fun w =>
      decide (w.a = 1 ∧ w.b = 1 ∧ w.d = 8 ∧ w.e = 4 ∧
        (w.zero = 3 ∨ 3 ∈ w.orders))) = true := by decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,hs⟩ := of_decide_eq_true (List.all_eq_true.mp hal _ hL)
  obtain ⟨u,hu⟩ : ∃ u, (col H).rootMultiplicity u = 3 := by
    rcases hs with hs|hs
    · exact ⟨0,hs⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho hs
    exact ⟨x,hx⟩
  rw [map_mul,← pow_one (center z Q)] at hv
  obtain ⟨W,hw,hW⟩ := DoubleSix.carry hv (by decide) path
  rw [pow_one] at hw
  rw [at_split g t c s hu hw,hW,border_center,eval_comp,eval_add,eval_C,eval_X,zero_add]

end FourTwoFive

end J2.Orbit360
