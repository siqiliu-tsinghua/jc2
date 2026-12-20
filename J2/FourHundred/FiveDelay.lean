module

public import J2.Residue.ChildDelay
public import J2.TwoForty.Triple.Away

/-! # Local moment delays for the two fivefold points of a three-to-five pair -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Five
open Polynomial Poles Residue Cluster Opposite

variable {p q d e i : ℕ}

theorem options {j : ℕ} {xs : List ℕ}
    (ht : (⟨p,q,d,e,j,xs⟩ : Choice) ∈ live 3 5 30 9 30 0 1 5) :
    ((p = 5 ∧ q = 1 ∧ d = 5 ∧ e = 4) ∨ (p = 9 ∧ q = 2 ∧ d = 15 ∧ e = 9)) ∧
      ∀ m ∈ j :: xs, m ≤ 2 := by
  have hh : ((live 3 5 30 9 30 0 1 5).all fun c =>
    decide ((c.a = 5 ∧ c.b = 1 ∧ c.d = 5 ∧ c.e = 4) ∨
      (c.a = 9 ∧ c.b = 2 ∧ c.d = 15 ∧ c.e = 9)) &&
    (c.zero :: c.orders).all fun m => decide (m ≤ 2)) = true := by decide +kernel
  have ha := List.all_eq_true.mp hh _ ht
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using ha

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G : Plane K} {v z : K} {L : Polynomial K}

theorem child (g : Chart U V 3 5 30 9 5) (t : Tie U V 3 5 5 p q)
    (u : Cut 3 5 30 9 5 p q d e) (s : Split U V H 3 5 5 p q)
    (ho : Orbits (GD.unitLeading (col H)) L q ((col H).rootMultiplicity 0))
    (hl : (⟨p,q,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live 3 5 30 9 30 0 1 5)
    (hi : i+11*p < 67*q)
    (hv : AtIndex (focus p q 15 U) (G*focus p q 25 V) 15 128 i v) : v = 0 := by
  obtain ⟨hc,hh⟩ := options hl
  refine g.after_split t u s hv ?_ ?_
  · rcases hc with h|h <;> omega
  intro z m hm he
  subst m
  have hx := hh _ (TwoForty.First.member (s.col_ne t.bp) ho z hm)
  have hm' : (col H).rootMultiplicity z = 1 ∨ (col H).rootMultiplicity z = 2 := by omega
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases hm' with h|h <;> rw [h]
  · exact .inl ⟨by decide,by omega⟩
  · exact .inr ⟨by decide,12,5,by decide +kernel,by decide,rfl,by omega,by decide⟩
  · exact .inl ⟨by decide,by omega⟩
  exact .inr ⟨by decide,37,5,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem delay (h : Chart (center z P) (center z Q) 3 5 30 9 5)
    (hi : i ≤ 66 ∨ i = 67 ∧ G = y K - MvPolynomial.C z) :
    Silent P (G*Q) 3 5 512 i z := by
  obtain ⟨U,V,p,q,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g (n := 30) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u ht s hm
  have hp := t.ap
  have hp' : p ≤ 9 := by rcases (options hl).1 with h|h <;> omega
  have hq := t.bp
  obtain ⟨a,T,hc⟩ := path.carry
  have hd : ∃ n : ℕ, n ≤ 1 ∧ q*i+1 ≤ 67*q+n ∧
      x K^n ∣ test p q z a (zoom p q T) G := by
    rcases hi with hi|⟨rfl,rfl⟩
    · have := Nat.mul_le_mul_left q hi
      exact ⟨0,by decide,by omega,by rw [pow_zero]; exact one_dvd _⟩
    refine ⟨1,le_rfl,by omega,?_⟩
    rw [test,map_sub,subst_y,subst_C,add_assoc,add_assoc,add_sub_cancel_left,pow_one]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne') _) (dvd_add
      (dvd_mul_of_dvd_right (dvd_pow_self (x K) hq.ne') _)
      (dvd_mul_of_dvd_left (dvd_pow_self (x K) (show 2*q ≠ 0 by omega)) _))
  obtain ⟨n,hn,hi,W,hW⟩ := hd
  intro v hv
  rcases lt_or_ge (q*i+p*14) (p*25+n) with he|he
  · exact hc.early hv (by decide) t.ap t.bp t.first t.second ⟨_,hW⟩ he (by omega)
  exact child g t u s ho hl (i := q*i+p*14-(p*25+n)) (G := W)
    (by omega) (hc.descend hv (by decide) t.ap t.bp t.first t.second hW (by omega) (by omega))

end J2.FourHundred.Five
