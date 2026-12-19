module

public import J2.ThreeEightyFour.AtSix
public import J2.CommonRow.Compatible
import J2.ThreeQuartets.Moment
public import J2.Residue.WeightDescend
import J2.Poles.GroupMoments

/-! # The first moment at either root of multiplicity eight -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Eights
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

theorem at_six (h : Chart (center z P) (center z Q) 3 4 8 3 6)
    (hv : Value (center z P) (center z (G*Q)) 18 160 9 v) : v = 0 := by
  by_contra hn
  obtain ⟨H,L,t,c,s,h₀,ho,hl⟩ := unique_split h h.parent_index (by decide +kernel)
    (a := 1) (b := 2) (d := 10) (e := 5) (j := 0) (l := [3]) (by decide +kernel) (by decide)
  have hh : Carry (center z P) (center z Q) (center z P) (center z Q) 0 0 := by
    intro G m N i v _ h
    simpa using h
  obtain ⟨x,q,m,hq,hp,he,hu⟩ := hh.weight_child hv hn h.rp h.kp t s
    (d := 0) (by rw [pow_zero,one_mul]) (j := 11) (M := 100) (by decide) (by decide) (by decide)
  rw [← h₀] at ho
  have hx := ho.order_of_singleton (s.col_ne t.bp) h₀ hl (z := x) (by omega)
  rw [hx] at he
  subst m
  exact hq (weight_early (h.child t c s x hx (by decide)) (a := 13) (b := 4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hu)

theorem relation (h : Exterior 3 4 32 6 16 208 2 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hv : Value (center z P) (center z Q) 24 400 37 v)
    (hw : Value (center z P) (center z (y K*Q)) 24 400 37 w) : w = z*v := by
  by_contra he
  have hc := h.toFace.chart hz (by decide)
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,c,s,ho,hl⟩ := h.index.choices hz hc hc.parent_index
    (by decide +kernel)
  rw [show (live 3 4 32 6 8 0 1 8).filter (compatible 3 4 32 208) = [
    ⟨3,1,8,3,6,[2]⟩,⟨3,1,8,3,2,[6]⟩,⟨3,1,8,3,0,[6,2]⟩] by decide +kernel] at hl
  have hd : i = 3 ∧ j = 1 ∧ d = 8 ∧ e = 3 ∧
      ((col H).rootMultiplicity 0 = 6 ∨ 6 ∈ Opposite.masses L) := by
    simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,h₆⟩|⟨rfl,rfl,rfl,rfl,_,h₆⟩
    · exact ⟨rfl,rfl,rfl,rfl,.inl h₀⟩
    all_goals exact ⟨rfl,rfl,rfl,rfl,.inr (by simp [h₆])⟩
  obtain ⟨rfl,rfl,rfl,rfl,hd⟩ := hd
  obtain ⟨a,ha⟩ : ∃ a : K, (col H).rootMultiplicity a = 6 := by
    rcases hd with h₀|h₆
    · exact ⟨_,h₀⟩
    obtain ⟨a,_,ha⟩ := Cluster.realize (s.col_ne t.bp) ho h₆
    exact ⟨_,ha⟩
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨S,hs⟩ := ThreeQuartets.factor (zoom 3 1 T) 3 1 z α (by decide)
  obtain ⟨x,q,m,hq,hp,hx,hu⟩ := hh.weight_child (ThreeQuartets.residual hv hw) (sub_ne_zero.mpr he)
    g.rp g.kp t s hs (j := 9) (M := 160) rfl (by decide) (by decide)
  by_cases ht : x = a
  · subst x
    rw [ha] at hx
    subst m
    exact hq (at_six (g.child t c s a ha (by decide)) hu)
  have hl := Cover.two_orders (s.col_ne t.bp) ht
  rw [ha,hx,s.degree t.bp] at hl
  obtain ⟨B,R,hr,hb,hr'⟩ := hu
  have hu := hr.power_weight (by omega) hb (by decide) (hr'.trans_ne hq)
    (((g.focus_source t c).multiple S).centered x) (by omega)
  omega

end J2.ThreeEightyFour.Eights
