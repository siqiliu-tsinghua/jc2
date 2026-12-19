module

public import J2.CommonRow.Compatible
public import J2.OneNinetyTwo.Satellite
public import J2.Poles.SideFace
public import J2.Poles.NestedSplit

/-! # The four parents and the common terminal angle -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


/-- Leading data on the radius-one chart and the final triple. -/
structure Site (P Q : Plane K) (a b l J : K) : Prop where
  hn : a ≠ 0
  sep : b ≠ l
  first : border P = (C a*((X-C b)^3*(X-C l)))^3
  second : border Q = (C a*((X-C b)^3*(X-C l)))^4
  equation : localJac 36 48 P Q = MvPolynomial.C J*x K^75
  jn : J ≠ 0
  last : ∃ U V, Shifts 3 4 9 3 (center b P) (center b Q) U V ∧
    Chart U V 3 4 12 9 3 ∧ Tie U V 3 4 3 15 4

structure Input (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 3 4 16 10 16 P Q f J where
  common : Index 3 4 16 102 P Q f 100
  zero : f.rootMultiplicity 0 = 4

omit [CharZero K] [IsAlgClosed K] in
theorem Input.shift (h : Input P Q f J) (hi : 0 < i) (a : K) :
    Input (subst (x K) (shiftY i a) P) (subst (x K) (shiftY i a) Q) f J := by
  refine ⟨h.toFace.shear a hi,⟨h.common.pos,h.common.bound,h.common.primitive,?_⟩,h.zero⟩
  obtain ⟨F,g,hf,hg,hl⟩ := h.common.witness
  obtain ⟨W,hw,rfl⟩ := hg.eq
  refine ⟨F,_,hf,⟨hg.ne,subst (x K) (shiftY i a) W,?_,border_shear _ hi a⟩,hl⟩
  rw [hf.move,hw,map_mul,map_pow,subst_x]

theorem terminal (h : Chart (center z P) (center z Q) 3 4 12 9 3)
    (hi : Index 3 4 12 75 P Q f 75) (hz : f.rootMultiplicity z = 3) :
    ∃ U V, Shifts 3 4 9 3 (center z P) (center z Q) U V ∧
      Chart U V 3 4 12 9 3 ∧ Tie U V 3 4 3 15 4 := by
  obtain ⟨U,V,i,j,d,e,path,g,t,c,he|⟨_,H,s,hm⟩⟩ := h.resolve
  · have hh := c.critical_eq he h.bound (by decide)
    have hu : j*15 = i*4 := by omega
    obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime (show Nat.Coprime 15 4 by decide) hu
    exact ⟨_,_,path,g,t⟩
  have hd := s.degree t.bp
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (col H)
    (degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h.kp.ne'))
  have hp := (rootMultiplicity_pos (s.col_ne t.bp)).mpr hw
  have hl := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hm w)
  exact (lt_irrefl _ (hi.split hz path g t c s hp hl).1).elim

omit [CharZero K] [IsAlgClosed K] in
theorem no_shift {r s : ℕ} (path : Shifts r s c k P Q U V)
    (t : Tie U V r s k 1 1) : U = P ∧ V = Q := by
  cases path with
  | refl => exact ⟨rfl,rfl⟩
  | push path u _ sp hz =>
    have := sp.after u hz t
    have := u.ap
    omega

theorem site_of_split (h : Face 3 4 D c k P Q f J)
    (hI : Index 3 4 D ((3+4)*D-c) P Q f m) (hr : m*12 = D*75)
    (hz : f.rootMultiplicity z = 4) (path : Shifts 3 4 c 4 (center z P) (center z Q) U V)
    (g : Chart U V 3 4 D c 4) (t : Tie U V 3 4 4 i 1)
    (cut : Cut 3 4 D c 4 i 1 12 9) (s : Split U V H 3 4 4 i 1)
    (hb : (col H).rootMultiplicity b = 3) :
    ∃ a b l, Site (focus i 1 12 U) (focus i 1 16 V) a b l J := by
  have hn := s.col_ne t.bp
  obtain ⟨_,j,he,hi⟩ := hI.split hz path g t cut s (show 0 < (col H).rootMultiplicity b by omega)
    (by omega)
  obtain rfl : j = 75 := Nat.eq_of_mul_eq_mul_left h.dp (he.symm.trans hr)
  have hb' := (GD.unit_order hn b).trans hb
  have ht := terminal (g.child t cut s b hb (by decide)) hi hb'
  obtain ⟨l,hl,hf⟩ := last_linear (GD.unit_monic hn) ((GD.unit_degree hn).trans (s.degree t.bp)) hb'
  obtain ⟨A,hA,ha⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hA
  obtain ⟨p,q,_,_,hp,hq⟩ := s.powers
  refine ⟨_,b,l,ha,hl,?_,?_,?_,h.jn,ht⟩
  · rw [← hf]
    refine border_from_top hn (s.degree t.bp) (p := p) ?_ ((t.first.initial_top t.bp).trans
      (by rw [path.border_eq.1]; exact centered_top h.first hA))
    change border (focus i 1 (3*4) U) = _
    rw [focus,t.first.border_reindex]
    change col (front _ _ _ _) = _
    rw [hp,map_mul,col_C,map_pow]
  · rw [← hf]
    refine border_from_top hn (s.degree t.bp) (p := q) ?_ ((t.second.initial_top t.bp).trans
      (by rw [path.border_eq.2]; exact centered_top h.second hA))
    change border (focus i 1 (4*4) V) = _
    rw [focus,t.second.border_reindex]
    change col (front _ _ _ _) = _
    rw [hq,map_mul,col_C,map_pow]
  have hj := inward_source t.first t.second (path.keep (h.centered z))
  rw [Nat.cast_one,Int.cast_one,one_mul J] at hj
  have hw := cut.weight
  have hs := cut.source
  convert hj using 3 <;> first | rfl | omega

theorem sites (h : Input P Q f J) (hz : f.rootMultiplicity z = 4) :
    Bound (inward 1 1) (center z P) (-12) ∧ Bound (inward 1 1) (center z Q) (-16) ∧
    ∃ a b l, Site (focus 1 1 12 (center z P)) (focus 1 1 16 (center z Q)) a b l J := by
  have hc := h.toFace.chart hz (by decide)
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,cut,s,ho,hl⟩ := h.common.choices hz hc hc.parent_index
    (by decide +kernel)
  rw [show (live 3 4 16 10 4 0 1 4).filter (compatible 3 4 16 100) = [
    ⟨1,1,12,9,3,[1]⟩,⟨1,1,12,9,1,[3]⟩,⟨1,1,12,9,0,[3,1]⟩] by decide +kernel] at hl
  have hd : i = 1 ∧ j = 1 ∧ d = 12 ∧ e = 9 ∧
      ((col H).rootMultiplicity 0 = 3 ∨ 3 ∈ Opposite.masses L) := by
    simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,h₃⟩|⟨rfl,rfl,rfl,rfl,_,h₃⟩
    · exact ⟨rfl,rfl,rfl,rfl,.inl h₀⟩
    all_goals exact ⟨rfl,rfl,rfl,rfl,.inr (by simp [h₃])⟩
  obtain ⟨rfl,rfl,rfl,rfl,hd⟩ := hd
  obtain ⟨rfl,rfl⟩ := no_shift path t
  have hn := s.col_ne t.bp
  obtain ⟨b,hb⟩ : ∃ b : K, (col H).rootMultiplicity b = 3 := by
    rcases hd with h₀|h₃
    · exact ⟨_,h₀⟩
    obtain ⟨b,_,hb⟩ := Cluster.realize hn ho h₃
    exact ⟨_,hb⟩
  exact ⟨t.first,t.second,site_of_split h.toFace h.common rfl hz path g t cut s hb⟩

end J2.FourClusters
