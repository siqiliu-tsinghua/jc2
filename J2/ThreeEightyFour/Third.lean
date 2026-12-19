module

public import J2.ThreeEightyFour.Cycle
public import J2.Residue.LevelZero

/-! # Excluding the four centres of the cubic orbit by two traces -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}

namespace Cycle

theorem Data.twin (h : Data P Q f J) (hz : f.rootMultiplicity z = 4)
    (hv : Value (center z P) (center z Q) 12 500 40 v)
    (hw : Value (center z Q) ((center z P)^3) 16 500 165 w) : TwinLaw (J/3) v w := by
  have hc := h.toFace.chart hz (by decide)
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,cut,s,ho,hl⟩ := h.index.choices hz hc hc.parent_index
    (by decide +kernel)
  rw [show (live 3 4 32 14 4 0 1 4).filter (compatible 3 4 32 200) = [
    ⟨5,1,12,9,3,[1]⟩,⟨5,1,12,9,1,[3]⟩,⟨5,1,12,9,0,[3,1]⟩] by decide +kernel] at hl
  have hd : i = 5 ∧ j = 1 ∧ d = 12 ∧ e = 9 ∧
      ((col H).rootMultiplicity 0 = 3 ∨ 3 ∈ Opposite.masses L) := by
    simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,h₃⟩|⟨rfl,rfl,rfl,rfl,_,h₃⟩
    · exact ⟨rfl,rfl,rfl,rfl,.inl h₀⟩
    all_goals exact ⟨rfl,rfl,rfl,rfl,.inr (by simp [h₃])⟩
  obtain ⟨rfl,rfl,rfl,rfl,hd⟩ := hd
  have hn := s.col_ne t.bp
  obtain ⟨b,hb⟩ : ∃ b : K, (col H).rootMultiplicity b = 3 := by
    rcases hd with h₀|h₃
    · exact ⟨_,h₀⟩
    obtain ⟨b,_,hb⟩ := Cluster.realize hn ho h₃
    exact ⟨_,hb⟩
  obtain ⟨_,_,_,hs⟩ := site_of_split h.toFace h.index rfl hz path g t cut s hb
  exact hs.twin
    ((hv.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
      (by decide) (by decide))
    ((hw.power_path (by decide) path).next_power (by decide) t.ap t.bp t.first t.second
      (by decide) (by decide))

theorem Data.exclude (h : Data P Q f J) : False := by
  obtain ⟨a,b,l,r⟩ := h.roots
  have hv : AtIndex P Q 48 500 40 0 := above_level h.low h.high
    (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
    (by rw [h.first,natDegree_pow,h.degree]) (by decide) (by decide) (by decide)
  have hp : Level (dir 1 2) (P^3) 144 := (h.low.pow 3).mono (by decide)
  have hw : AtIndex Q (P^3) 64 500 165 0 := above_level h.high hp
    (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)
    (by rw [h.second,natDegree_pow,h.degree]) (by decide) (by decide) (by decide)
  obtain ⟨u,v,he,hu,hv⟩ := r.traces_mod (r := 3) (s := 96) (t := 128) (d := 2) (e := 2)
    h.monic h.degree h.first (by decide) h.leftGrid h.rightGrid (by decide) (by decide)
    (by decide) (by decide) hv
  obtain ⟨p,q,he',hp',hq'⟩ := r.traces_mod (r := 4) (s := 128) (t := 288) (d := 2) (e := 2)
    h.monic h.degree h.second (by decide) h.rightGrid (h.leftGrid.pow 3)
    (by decide) (by decide) (by decide) (by decide) hw
  rw [map_pow] at hp' hq'
  have ht := h.twin (r.orders 0 (by simp)) hu hp'
  have hs := h.twin (r.orders a (by simp)) hv hq'
  rw [show u = -3*v by linear_combination -he,show p = -3*q by linear_combination -he'] at ht
  exact conflict (div_ne_zero h.jn (by norm_num)) ht hs

end Cycle

theorem track3 (g : Routed P Q H z 3 4 80 16 12 4 4 1 4 3 3 ⟨80,16,[(⟨80,16,17,3,16⟩,[4])]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := Cycle.input g
  exact h.exclude

end J2.ThreeEightyFour
