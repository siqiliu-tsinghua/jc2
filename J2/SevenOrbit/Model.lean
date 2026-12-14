module

public import J2.SevenOrbit.Orbit
public import J2.Path.Axis
public import J2.Pivot.Reverse
public import J2.Residue.DivideDir

/-! # The opposite chart of the (176,264) crossing -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot Opposite

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {z J w α β : K} {f : Polynomial K}
  {r : ℕ}

theorem reverse_column (hp : Bound (mixed 2 1) P (↑(r*8:ℕ)))
    (hn : Bound (reverseDir 2 3) P (↑(r*16:ℕ))) (α : K) :
    Bound (dir 2 1) (column (r*8) α P) (↑(r*32:ℕ)) ∧
    retreat 1 2 (r*32) (column (r*8) α P) =
      MvPolynomial.C α * reindex (reverseDir 2 3) (↑(r*16:ℕ)) 1 P := by
  constructor
  · apply Bound.C_mul
    intro d hd
    obtain ⟨v,hv,rfl⟩ := reindex_hit hd
    have hl := hn v hv
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hv)),wt_mixed]
    rw [reverseDir,wt_dir] at hl
    omega
  rw [column,retreat,reindex_C_mul,P.as_sum,map_sum,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_dir,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hd)),wt_mixed,reverseDir,wt_dir]
  congr 3
  omega

theorem reverse_order (hp : Bound (mixed 2 1) P (↑(r*8:ℕ)))
    (hn : Bound (reverseDir 2 3) P (↑(r*16:ℕ)))
    (he : face (reverseDir 2 3) (↑(r*16:ℕ)) P = MvPolynomial.C β*(flip H)^r)
    (hβ : β ≠ 0) (hh : row H ≠ 0) (ho : (row H).rootMultiplicity w = 16)
    (hu : border (column (r*8) α P) ≠ 0) :
    (border (retreat 1 2 (r*32) (column (r*8) α P))).rootMultiplicity w = r*16 := by
  have hα : α ≠ 0 := by intro hz; simp [column,hz] at hu
  rw [(reverse_column hp hn α).2,map_mul,border_C,hn.border_reindex,he]
  change (C α * col (MvPolynomial.C β * (flip H)^r)).rootMultiplicity w = _
  rw [map_mul,map_pow,col_C,col_flip,← mul_assoc,← map_mul,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hα hβ))
      (pow_ne_zero _ hh)),rootMultiplicity_C,zero_add,order_pow hh,ho]

structure Model (P Q : Plane K) (f : Polynomial K) (z w J : K) : Prop extends High P Q f z J where
  wn : w ≠ 0
  backP : Bound (dir 2 1) P 64
  backQ : Bound (dir 2 1) Q 96
  ordP : ∀ t, t = w ∨ t = -w → (border (retreat 1 2 64 P)).rootMultiplicity t = 32
  ordQ : ∀ t, t = w ∨ t = -w → (border (retreat 1 2 96 Q)).rootMultiplicity t = 48

theorem Model.unitBack (g : Model P Q f z w J) : MonicY (retreat 1 2 64 P) 64 :=
  g.unit.dir_invert (b := 1) g.backP (by decide : (0:ℤ) < 2)

theorem Model.source (g : Model P Q f z w J) :
    localJac 32 48 (retreat 1 2 64 P) (retreat 1 2 96 Q) =
      MvPolynomial.C (((-2:ℤ):K)*J)*x K^81 := by
  have hp : Bound (inward (-1) (-2)) P 64 := g.backP
  have hq : Bound (inward (-1) (-2)) Q 96 := g.backQ
  have he : localJac 16 24 P Q = MvPolynomial.C J*x K^39 := g.equation
  have ht := inward_source hp hq he
  rw [show (-2:ℤ)*16+64 = 32 by decide,show (-2:ℤ)*24+96 = 48 by decide,
    show ((64:ℤ)+96+ -1+ -2*↑(39:ℕ)).toNat = 81 by decide] at ht
  exact ht

variable [CharZero K] [IsAlgClosed K]
open scoped Classical

omit [IsAlgClosed K] in
theorem Model.source_ne (g : Model P Q f z w J) : ((-2:ℤ):K)*J ≠ 0 :=
  mul_ne_zero (by norm_num) g.jn

theorem realize (h : Routed P Q H z 2 3 56 32 56 32 2 1 8 1 28 ⟨56,8,[]⟩) :
    ∃ (U V : Plane K) (f : Polynomial K) (t w J : K), Model U V f t w J := by
  obtain ⟨i,j,hi⟩ := h.inherited
  obtain ⟨F,c,G,p,t,d,e,o,hm⟩ := h.reverse
  have hx : (⟨p,t,d,(row F).rootMultiplicity 0,masses G⟩ : Label) ∈
      (marks 56 32 8 1).filter (Label.axisTest 8) :=
    List.mem_filter.mpr ⟨hm,decide_eq_true (hi.axis h.toBranch e)⟩
  rw [show (marks 56 32 8 1).filter (Label.axisTest 8) =
    [⟨2,3,16,0,[16]⟩] by decide +kernel,List.mem_singleton,Label.mk.injEq] at hx
  obtain ⟨rfl,rfl,rfl,_,hc⟩ := hx
  obtain ⟨a,_,ha⟩ := (masses_mem G).mp (show 16 ∈ masses G by simp [hc])
  have hn : a ≠ 0 := by intro hz; rw [hz,rootMultiplicity_eq_zero o.nz] at ha; contradiction
  obtain ⟨w,hw,ho⟩ := o.realize a hn
  have hs : ∀ u, u = w ∨ u = -w → (row F).rootMultiplicity u = 16 := by
    rintro u (rfl|rfl)
    · exact ho.trans ha
    rw [o.order (neg_ne_zero.mpr hw),neg_sq,← o.order hw,ho,ha]
  have h' := shift_branch h.toBranch c
  obtain ⟨α,β,J,g⟩ := input h'
  obtain ⟨s,l,hs',hl,hp,hq⟩ := e.powers
  have h₁ : Bound (mixed 2 1) (shift c P) (↑(2*8:ℕ)) := h'.leading_left.bound
  have h₂ : Bound (mixed 2 1) (shift c Q) (↑(3*8:ℕ)) := h'.leading_right.bound
  refine ⟨_,_,_,_,w,_,g,hw,(reverse_column (r := 2) h₁ e.first.bound α).1,
    (reverse_column (r := 3) h₂ e.second.bound β).1,?_,?_⟩
  · exact fun u hu => reverse_order (r := 2) h₁ e.first.bound hp hs' e.ne (hs u hu) g.unit.border_ne
  intro u hu
  apply reverse_order (r := 3) h₂ e.second.bound hq hl e.ne (hs u hu)
  rw [g.second]
  exact pow_ne_zero _ g.monic.ne_zero

end J2.SevenOrbit
