module

public import J2.TwoHundred.Input
public import J2.Cluster.Tree
public import J2.Poles.Translate

/-! # The two possible partitions at the 3/2 split -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Cluster Opposite GD

variable {K : Type*} [Field K] {P Q H : Plane K} {f L : Polynomial K}

abbrev upper (Q : Plane K) := focus 3 2 (4*6) Q

structure Stage (P Q : Plane K) (f : Polynomial K) : Prop where
  chart : Chart P Q 3 4 10 4 6
  tie : Tie P Q 3 4 6 3 2
  monic : f.Monic
  degree : f.natDegree = 6
  first : ∃ a : K, a ≠ 0 ∧ border (child P) = C a*f^3
  second : ∃ b : K, b ≠ 0 ∧ border (upper Q) = C b*f^4
  equation : ∃ J : K, J ≠ 0 ∧ localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) (child P) (upper Q) = MvPolynomial.C J*x K^((3+4)*2-5)
  clock : ∃ S, Clock 5 2 f S (-(↑(2:ℕ):K)/↑(3:ℕ))
  branch : ∀ z : K, ∀ m : ℕ, f.rootMultiplicity z = m → 0 < m →
    Chart (center z (child P)) (center z (upper Q)) 3 4 2 5 m

def Central (f : Polynomial K) := f.rootMultiplicity 0 = 4 ∧
  ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ f.rootMultiplicity a = 1 ∧ f.rootMultiplicity b = 1

def Pairs (f : Polynomial K) := ∃ L, Orbits f L 2 0 ∧ masses L = [1,1,1]

theorem scalar_lead {g : Polynomial K} {m : ℕ} {a : K}
    (hg : g ≠ 0) (ha : a ≠ 0) (hh : border P = C a*g^m) :
    ∃ b, b ≠ 0 ∧ border P = C b*(unitLeading g)^m := by
  have hn := leadingCoeff_ne_zero.mpr hg
  refine ⟨a*g.leadingCoeff^m,mul_ne_zero ha (pow_ne_zero m hn),?_⟩
  rw [hh,unitLeading,mul_pow,map_mul,map_pow]
  have hi := congrArg (fun x : K => C x) (mul_inv_cancel₀ hn)
  rw [map_mul,map_one] at hi
  rw [mul_mul_mul_comm,← mul_pow,hi,one_pow,mul_one]

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem stage (h : Chart P Q 3 4 10 4 6) (t : Tie P Q 3 4 6 3 2)
    (u : Cut 3 4 10 4 6 3 2 2 5) (s : Split P Q H 3 4 6 3 2) :
    Stage P Q (unitLeading (col H)) := by
  have hn := s.col_ne t.bp
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := s.powers
  refine ⟨h,t,unit_monic hn,(unit_degree hn).trans (s.degree t.bp),scalar_lead (m := 3) hn ha ?_,
    scalar_lead (m := 4) hn hb ?_,Cluster.source h t u,?_,?_⟩
  · rw [child,focus,t.first.border_reindex]
    change col (front P (3*6) 3 2) = _
    rw [h₁,map_mul,map_pow,col_C]
  · rw [upper,focus,t.second.border_reindex]
    change col (front Q (4*6) 3 2) = _
    rw [h₂,map_mul,map_pow,col_C]
  · obtain ⟨S,hs,_⟩ := h.clock t u s
    exact ⟨S,unit_clock hs⟩
  · intro z m hz hm
    rw [unit_order hn] at hz
    exact h.child t u s z hz (by omega)

theorem resolve (h : Chart P Q 3 4 10 4 6) :
    ∃ U V f, Shifts 3 4 4 6 P Q U V ∧ Stage U V f ∧ (Central f ∨ Pairs f) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 3 10 10 := fun _ _ h _ => h
  obtain ⟨L,ho,hL⟩ := Cluster.split g hn (grid_one _) (grid_one _) t u hlt s hm
  have eq : live 3 4 10 4 10 0 1 6 =
      [⟨3,2,2,5,4,[1]⟩,⟨3,2,2,5,0,[1,1,1]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;>
    refine ⟨U,V,_,path,stage g t u s,?_⟩
  · have hu := s.col_ne t.bp
    obtain ⟨x,hx,hx'⟩ := Cluster.realize hu ho (show 1 ∈ masses L by simp [hl])
    have hy : -x ≠ 0 := neg_ne_zero.mpr hx
    refine .inl ⟨(unit_order hu 0).trans h₀,x,-x,hx,hy,
      fun he => hx (by linear_combination he/2),(unit_order hu x).trans hx',?_⟩
    rw [ho.order hy,neg_sq,← ho.order hx,unit_order hu,hx']
  · rw [h₀] at ho
    exact .inr ⟨L,ho,hl⟩

end J2.TwoHundred
