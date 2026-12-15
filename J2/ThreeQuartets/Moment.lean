module

public import J2.ThreeQuartets.Origin
public import J2.Residue.WeightDescend
public import J2.Residue.Linear
public import J2.Poles.GroupMoments
public import J2.Cover.Orbit

/-! # The first moment on the two possible fourfold subtrees -/

@[expose] public section
noncomputable section
namespace J2.ThreeQuartets
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem factor (G : Plane K) (a b : ℕ) (z α : K) (ha : b ≤ a) :
    ∃ T, test a b z α G (y K-MvPolynomial.C z) = x K^b*T := by
  refine ⟨x K^(a-b)*y K+MvPolynomial.C α+x K^b*G,?_⟩
  rw [test,map_sub,subst_y,subst_C,show x K^a = x K^b*x K^(a-b) by
    rw [← pow_add,Nat.add_sub_of_le ha],mul_comm 2 b,pow_mul,sq]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem residual (hv : Value (center z P) (center z Q) m N i v)
    (hw : Value (center z P) (center z (y K*Q)) m N i w) :
    Value (center z P) (center z ((y K-MvPolynomial.C z)*Q)) m N i (w-z*v) := by
  simpa only [map_mul,map_sub,map_add,add_mul,center,subst_C,pow_zero,one_mul,sub_mul,sub_eq_add_neg,
    map_neg,neg_mul,Nat.add_zero] using hw.add (hv.pad (-z) 0)

theorem at_integral (h : Chart U V 3 4 12 5 4) (t : Tie U V 3 4 4 2 1)
    (c : Cut 3 4 12 5 4 2 1 4 3) (s : Split U V H 3 4 4 2 1)
    (hz : (col H).rootMultiplicity a = 3)
    (path : Shifts 3 4 5 4 (center z P) (center z Q) U V)
    (hv : Value (center z P) (center z Q) 12 300 15 v)
    (hw : Value (center z P) (center z (y K*Q)) 12 300 15 w) : w = z*v := by
  by_contra he
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨S,hs⟩ := factor (zoom 2 1 T) 2 1 z α (by decide)
  obtain ⟨x,q,m,hq,hp,ho,hu⟩ := hh.weight_child (residual hv hw) (sub_ne_zero.mpr he)
    h.rp h.kp t s hs (j := 4) (M := 100) rfl (by decide) (by decide)
  by_cases ha : x = a
  · subst x
    rw [hz] at ho
    subst m
    exact hq (weight_early (h.child t c s a hz (by decide)) (a := 5) (b := 4)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hu)
  have hh := Cover.two_orders (s.col_ne t.bp) ha
  rw [hz,ho,s.degree t.bp] at hh
  have hm : m = 1 := by omega
  rw [hm] at hu
  obtain ⟨B,R,hr,hb,hr'⟩ := hu
  have hv := hr.power_weight (by decide) hb (by decide) (hr'.trans_ne hq)
    (((h.focus_source t c).multiple S).centered x) (by decide)
  norm_num at hv

open Opposite

theorem inner (h : Chart (center z P) (center z Q) 3 4 4 5 2)
    (hv : Value (center z P) (center z (G*Q)) 6 100 3 v) : v = 0 := by
  by_contra hn
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 3 4 4 5 2 0 1 2 = [⟨1,2,6,9,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨x,q,m,hq,hp,hx,hu⟩ := hh.weight_child hv hn g.rp g.kp t s
    (d := 0) (by rw [pow_zero,one_mul]) (j := 3) (M := 100) rfl (by decide) (by decide)
  have hz := ho.order_of_singleton (s.col_ne t.bp) h₀ hl (z := x) (by omega)
  rw [hz] at hx
  subst m
  exact hq (weight_early (g.child t c s x hz (by decide)) (a := 11) (b := 2)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hu)

theorem at_half (h : Chart U V 3 4 12 5 4) (t : Tie U V 3 4 4 5 2)
    (c : Cut 3 4 12 5 4 5 2 4 5) (s : Split U V H 3 4 4 5 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 ((col H).rootMultiplicity 0))
    (h₀ : (col H).rootMultiplicity 0 = 0) (hl : masses L = [2])
    (path : Shifts 3 4 5 4 (center z P) (center z Q) U V)
    (hv : Value (center z P) (center z Q) 12 300 15 v)
    (hw : Value (center z P) (center z (y K*Q)) 12 300 15 w) : v = 0 ∧ w = z*v := by
  constructor
  · by_contra hn
    obtain ⟨x,q,m,hq,hp,hx,hu⟩ := (hv.shifts (by decide) path).descend hn h.rp h.kp t s
      (j := 5) (M := 100) rfl (by decide) (by decide)
    have hz := ho.order_of_singleton (s.col_ne t.bp) h₀ hl (z := x) (by omega)
    rw [hz] at hx
    subst m
    exact hq (OneNinetyTwo.after_half (h.child t c s x hz (by decide)) hu)
  by_contra he
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨S,hs⟩ := factor (zoom 5 2 T) 5 2 z α (by decide)
  obtain ⟨x,q,m,hq,hp,hx,hu⟩ := hh.weight_child (residual hv hw) (sub_ne_zero.mpr he)
    h.rp h.kp t s hs (j := 3) (M := 100) rfl (by decide) (by decide)
  have hz := ho.order_of_singleton (s.col_ne t.bp) h₀ hl (z := x) (by omega)
  rw [hz] at hx
  subst m
  exact hq (inner (h.child t c s x hz (by decide)) hu)

theorem choices : live 3 4 12 5 4 0 1 4 = [
    ⟨2,1,4,3,3,[1]⟩,⟨2,1,4,3,1,[3]⟩,⟨2,1,4,3,0,[3,1]⟩,⟨5,2,4,5,0,[2]⟩] :=
  by decide +kernel

theorem point (h : Face 3 4 12 5 12 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hv : Value (center z P) (center z Q) 12 300 15 v)
    (hw : Value (center z Q) ((center z P)^3) 16 300 62 w)
    (hu : Value (center z P) (center z (y K*Q)) 12 300 15 u) :
    u = z*v ∧ (v = 0 ∨ TwinLaw J v w) := by
  obtain ⟨A,he,ha⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hh := h.chart hz (by decide)
  obtain ⟨U,V,i,j,d,e,path,g,t,c,hend|⟨hlt,H,s,hm⟩⟩ := hh.resolve
  · exact absurd (g.gridEnd t c hend (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  rw [choices] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩ | ⟨rfl,rfl,rfl,rfl,_,h₃⟩ |
    ⟨rfl,rfl,rfl,rfl,_,h₃⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₂⟩
  case inr.inr.inr =>
    obtain ⟨he,hf⟩ := at_half g t c s ho h₀ h₂ path hv hu
    exact ⟨hf,.inl he⟩
  all_goals
    have hs := s.col_ne t.bp
    have hx : ∃ a : K, (col H).rootMultiplicity a = 3 := by
      first
      | exact ⟨0,h₀⟩
      | obtain ⟨x,_,hx⟩ := Cluster.realize hs ho (show 3 ∈ masses L by simp [h₃])
        exact ⟨x,hx⟩
    obtain ⟨x,hx⟩ := hx
    obtain ⟨α,β,_,_,hf,hg⟩ := s.powers
    have hp : border (focus 2 1 12 U) = C α*(col H)^3 := by
      rw [focus,t.first.border_reindex]
      change col (front _ _ _ _) = _
      rw [hf,map_mul,col_C,map_pow]
    have hq : border (focus 2 1 16 V) = C β*(col H)^4 := by
      rw [focus,t.second.border_reindex]
      change col (front _ _ _ _) = _
      rw [hg,map_mul,col_C,map_pow]
    refine ⟨at_integral g t c s hx path hv hu,.inr ?_⟩
    exact integral t.first t.second hs (s.degree t.bp) hx hp hq ha
      (by rw [path.border_eq.1]; exact centered_top h.first he)
      (by rw [path.border_eq.2]; exact centered_top h.second he)
      h.jn (path.keep (h.centered z))
      (hv.shifts (by decide) path) (hw.power_path (by decide) path)

end J2.ThreeQuartets
