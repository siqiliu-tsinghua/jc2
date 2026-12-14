module

public import J2.Residue.ChildDelay
public import J2.Residue.CarryQuadratic
public import J2.TwoForty.Triple.Away

/-! # Strict delay on every child of the outer fivefold point -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial Residue Cluster Opposite

variable {p q d e i j n w : ℕ}

theorem options {xs : List ℕ} (ht : (⟨p,q,d,e,j,xs⟩ : Choice) ∈ live 2 3 15 5 15 0 1 5) :
    (p = 8 ∧ q = 3 ∧ d = 5 ∧ e = 7 ∧ j = 2 ∧ xs = [1]) ∨
    (p = 13 ∧ q = 5 ∧ d = 10 ∧ e = 12 ∧ j = 0 ∧ xs = [1]) ∨
    (p = 14 ∧ q = 5 ∧ d = 5 ∧ e = 11 ∧ j = 0 ∧ xs = [1]) := by
  rw [show live 2 3 15 5 15 0 1 5 =
    [⟨8,3,5,7,2,[1]⟩,⟨13,5,10,12,0,[1]⟩,⟨14,5,5,11,0,[1]⟩] by decide +kernel] at ht
  simpa only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] using ht

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G T : Plane K} {v z a b : K} {L : Polynomial K}

theorem delayed (g : Chart U V 2 3 15 5 5) (t : Tie U V 2 3 5 p q)
    (u : Cut 2 3 15 5 5 p q d e) (s : Split U V H 2 3 5 p q)
    (ho : Orbits (GD.unitLeading (col H)) L q ((col H).rootMultiplicity 0))
    (hl : (⟨p,q,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live 2 3 15 5 15 0 1 5)
    (hi : i+p*6 < q*18)
    (hv : AtIndex (focus p q 10 U) (G*focus p q 15 V) 10 128 i v) : v = 0 := by
  have hc := options hl
  refine g.after_split t u s hv ?_ ?_
  · rcases hc with h|h|h <;> omega
  intro z m hm he
  subst m
  have hx := TwoForty.First.member (s.col_ne t.bp) ho z hm
  rcases hc with ⟨rfl,rfl,rfl,rfl,hz,hl⟩|⟨rfl,rfl,rfl,rfl,hz,hl⟩|⟨rfl,rfl,rfl,rfl,hz,hl⟩ <;>
    simp only [hz,hl,List.mem_cons,List.not_mem_nil,or_false] at hx
  · rcases hx with h|h
    · rw [h]
      exact .inr ⟨by decide,2,1,by decide +kernel,by decide,rfl,by omega,by decide⟩
    rw [h]
    exact .inr ⟨by decide,9,2,by decide +kernel,by decide,rfl,by omega,by decide⟩
  · rw [hx.resolve_left hm.ne']
    exact .inr ⟨by decide,19,2,by decide +kernel,by decide,rfl,by omega,by decide⟩
  rw [hx.resolve_left hm.ne']
  exact .inr ⟨by decide,7,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

/-- The first two coefficients of the common translation are chosen once,
before the numerator and the index. -/
theorem side (h : Chart (center z P) (center z Q) 2 3 15 5 5) :
    ∃ a b : K, ∀ (G : Plane K) (i : ℕ),
    (∀ (p q : ℕ) (T : Plane K), 2*q < p → p < 3*q → ∃ n : ℕ, n ≤ 3*q ∧
      q*i < q*18+n ∧ x K^n ∣ test p q z a (MvPolynomial.C b+x K^q*T) G) →
    Silent P (G*Q) 2 5 512 i z := by
  obtain ⟨U,V,p,q,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g (n := 15) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u ht s hm
  have hw : 2*q < p ∧ p < 3*q ∧ 3 ≤ q ∧ q ≤ 5 := by
    rcases options hl with h|h|h <;> omega
  obtain ⟨a,b,T,hT⟩ := path.quadratic_carry
  have hc : Carry (center z P) (center z Q) U V a (MvPolynomial.C b+x K*T) := by
    intro G m N i v
    simpa only [pow_one] using @hT 1 1 G m N i v
  refine ⟨a,b,?_⟩
  intro G i ht v hv
  obtain ⟨n,hn,hi,W,hW⟩ := ht p q (zoom p q T) hw.1 hw.2.1
  have hx : test p q z a (zoom p q (MvPolynomial.C b+x K*T)) G = x K^n*W := by
    simpa only [zoom,map_add,map_mul,subst_C,subst_x] using hW
  rcases lt_or_ge (q*i+p*9) (p*15+n) with he|he
  · exact hc.early hv (by decide) t.ap t.bp t.first t.second ⟨_,hx⟩ he (by omega)
  exact delayed g t u s ho hl (i := q*i+p*9-(p*15+n)) (G := W)
    (by omega) (hc.descend hv (by decide) t.ap t.bp t.first t.second hx (by omega) (by omega))

end J2.UnitGap
