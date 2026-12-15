module

public import J2.TwoEighty.Level
public import J2.TwoEighty.Quintic
public import J2.Cover.Full
public import J2.Path.Crossing
public import J2.Cover.Orbit

/-! # The isolated fivefold point with seven simple neighbours -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem sixth_moment (h : Data 4 5 4 3 12 1 P Q R f J)
    (ht : Level (dir 3 2) P (4*12) ∨
      ∀ b : K, (faceCol (dir 1 1) (↑(4*12:ℕ)) P).rootMultiplicity b ≤ 2*(4*4) ∧
        ((faceCol (dir 1 1) (↑(4*12:ℕ)) P).rootMultiplicity b = 2*(4*4) → b = 0))
    (g : Table (P^1) (quadWeight 0*Q) G (1*(4*12)) (2+5*12) 1) :
    entry G 6 (1*(4*12)-1) = 0 := by
  rcases ht with h₀|h₀
  · have hg : Level (dir 3 2) (quadWeight (0:K)) 2 := by
      simp only [quadWeight,map_zero,zero_mul,sub_zero]
      exact (bound_y K (dir 3 2)).mul (bound_y K _)
    apply h.table.weighted_kill g h.source (by decide) (L := 32) (H := 40) rfl rfl (by decide)
      (a := 2) (b := 3) (quad_level _) hg h₀ (by decide) (u := 1) rfl (by decide) (by decide)
      (d := 9) rfl (l := 72) rfl (by decide) (by decide) (k := 48) rfl
    refine .inr ⟨by decide,fun z => ?_⟩
    have hv : idx 0 (4*12) ∈ P.support := MvPolynomial.mem_support_iff.mpr
      (by rw [← border_coeff,h.table.monic.border_top]; exact one_ne_zero)
    have hd : (faceCol (dir 3 2) (↑(4*12:ℕ)*2) P).natDegree = 48 :=
      h₀.faceCol_degree hv (by decide) (by decide)
    refine ⟨(order_le_degree _ z).trans_eq hd,fun he => ?_⟩
    have hz : z = 0 := by
      by_contra hn
      have := (nonintegral_gap (w := dir 3 2) (A := ↑(4*12:ℕ)*2) (P := P) (by decide)).order_bound hn
      change (faceCol (dir 3 2) (↑(4*12:ℕ)*2) P).rootMultiplicity z = 48 at he
      rw [hd,he] at this
      omega
    have hh : faceCol (dir 3 2) (↑(2:ℕ)*↑(2:ℕ)) (quadWeight (0:K)) = X*X := by
      have hy := MvPolynomial.isWeightedHomogeneous_X K (dir 3 2) 1
      have hwt : MvPolynomial.IsWeightedHomogeneous (dir 3 2) (y K*y K) (↑(2:ℕ)*↑(2:ℕ)) :=
        hy.mul hy
      rw [quadWeight,map_zero,zero_mul,sub_zero,faceCol,hwt.weightedHomogeneousComponent_same]
      simp
    change (faceCol (dir 3 2) (↑(2:ℕ)*↑(2:ℕ)) (quadWeight (0:K))).eval z = 0
    rw [hh,hz,eval_mul,eval_X,mul_zero]
  apply h.table.weighted_kill g h.source (by decide) (L := 32) (H := 40) rfl rfl (by decide)
    (a := 1) (b := 1) (quad_level _) (quad_level _) h.table.first (by decide) (u := 0)
    rfl (by decide) (by decide) (d := 9) rfl (l := 9) rfl (by decide) (by decide) (k := 32) rfl
  refine .inr ⟨by decide,fun z => ?_⟩
  simp only [Nat.cast_one,Nat.cast_ofNat,mul_one,quad_face,eval_mul,eval_sub,eval_X,eval_C]
  exact ⟨(h₀ z).1,fun hz => by rw [(h₀ z).2 hz,zero_mul]⟩

theorem alone_of_value (g : Face 4 5 4 3 12 P Q f J)
    (hz : f.rootMultiplicity 0 = 5)
    (hv : Value (P^1) (G*Q) (1*(4*5)) 256 6 0) (hg : MomentLead 3 4 2 G) : False := by
  have ch := g.chart hz (by decide)
  obtain ⟨A,B,path,h',t⟩ := ch.forced (a := 3) (b := 4) (by decide +kernel) (by decide) rfl
  obtain ⟨L,hL,_⟩ := order_factor g.monic.ne_zero 0
  rw [hz] at hL
  have form := t.endForm h' path g.first g.second (g.centered 0) hL (d := 1) rfl (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [g.jn])
    (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  simp only [center,map_zero,add_zero,subst_id] at t form hterm
  obtain ⟨T,hd,hr,hdiv⟩ := hv.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    hg rfl (by decide) form.da
  rw [pow_one] at hr hdiv
  exact second_nonzero hterm (a := 1) one_ne_zero hd (hr.trans (zero_mul _)) (by simpa)

theorem alone (h : Data 4 5 4 3 12 1 P Q R f J)
    (hz : f.rootMultiplicity 0 = 5) (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    False := by
  obtain ⟨U,V,W,g,ht⟩ := h.triple_choice (by decide) (by decide) rfl
    (z := 0) (by omega) (by omega)
  obtain ⟨S,hS⟩ := g.table.power_table (by decide : 0 < 1) (by decide) (by decide)
    (quad_level 0)
  have hv := g.single_moment hS (by decide) hz (by decide) (by decide) hs (by decide)
    (N := 256) (i := 6) (by decide) (by decide) (sixth_moment g ht hS)
  exact alone_of_value g.toFace hz hv (MomentLead.quad (by decide))

theorem two_fives (h : Branch P Q H z 56 4 5 44 12 4 1 4 3 5) :
    ∃ U V W f J t, Data 4 5 4 3 12 1 U V W f J ∧ t ≠ 0 ∧
      f.rootMultiplicity 0 = 5 ∧ f.rootMultiplicity t = 5 ∧
      ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1 := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 44 12 4 1 4 3 5).corners 4 5 =
      [(0,[5,1,1,1,1,1,1]),(0,[5,5,1])] by decide +kernel] at hc
  have hn := pow_ne_zero 4 h.root_ne
  have hh := h.column_positions ho
  have ht := hh.order hn
  rw [pow_one,hz] at ht
  let f := (GD.unitLeading (col H)).comp (X+C (z^4))
  have hf (b : K) : f.rootMultiplicity b = (GD.unitLeading (col H)).rootMultiplicity (b+z^4) := by
    unfold f
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C];simp),
      eval_add,eval_X,eval_C]
  have h₀ : f.rootMultiplicity 0 = 5 := by rw [hf,zero_add,ht]
  obtain ⟨U',V',W',h'⟩ := (g.translate (z^4)).three_level (by decide) rfl (by decide)
    (z := 0) (by rw [h₀];decide) (by rw [h₀];decide)
  have hv (b : K) (hb : 1 < f.rootMultiplicity b) : f.rootMultiplicity b = 5 := by
    rw [hf] at hb ⊢
    by_cases he : b+z^4 = 0
    · rw [he] at hb
      have := (Cover.positive_zero h).2
      omega
    rw [hh.order he,pow_one] at hb ⊢
    have hm := (Opposite.masses_mem L).mpr
      ⟨_,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hb),rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    rcases hc with ⟨_,hc⟩|⟨_,hc⟩ <;> simp [hc] at hm <;> omega
  by_cases he : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact (alone h' h₀ he).elim
  push Not at he
  obtain ⟨t,ht',he⟩ := he
  refine ⟨_,_,_,_,_,t,h',ht',h₀,hv t he,?_⟩
  intro b hb hne
  have hw := three_orders h'.monic.ne_zero hb hne ht'.symm
  change f.rootMultiplicity b + f.rootMultiplicity 0 + f.rootMultiplicity t ≤ f.natDegree at hw
  have hd : f.natDegree = 12 := h'.degree
  change f.rootMultiplicity b ≤ 1
  by_contra! hh'
  rw [h₀,hv t he,hv _ hh',hd] at hw
  omega

end J2.TwoEighty
