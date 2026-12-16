module

public import J2.CoupledNines.Amplitudes
public import J2.CommonRow.Compatible

/-! # The remaining common index forces the fourfold cover at both nines -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

theorem filtered (i : Fin 58) :
    ((live 2 3 12 3 12 0 1 9).filter (compatible 2 3 12 i.val)).all
      (fun w => decide (i.val = 52 ∨ (i.val = 32 ∧ w = ⟨5,4,3,7,5,[1]⟩))) = true := by
  rw [approach.options]
  revert i
  decide +kernel

theorem head_power {m a b r : ℕ} (hp : Bound (inward a b) U (-((a:ℤ)*↑(r*m:ℕ))))
    (hb : 0 < b) (hf : f.Monic) (hd : f.natDegree = m)
    (hs : (border U).coeff (r*m) = u^r)
    (he : ∃ c : K, c ≠ 0 ∧ border (focus a b (r*m) U) = C c*f^r) :
    border (focus a b (r*m) U) = (C u*f)^r := by
  obtain ⟨c,_,hc⟩ := he
  have hd' : (f^r).natDegree = r*m := by rw [natDegree_pow,hd]
  have ht := hp.initial_top hb
  change (border (focus a b (r*m) U)).coeff (r*m) = _ at ht
  rw [hc,hs,coeff_C_mul,← hd',(hf.pow r).coeff_natDegree,mul_one] at ht
  rw [hc,ht,mul_pow,map_pow]

variable [IsAlgClosed K]

theorem one_orbit {l : ℕ} (hf : f.Monic)
    (ho : Orbits f L l 5) (hl : Opposite.masses L = [1]) :
    ∃ d : K, d ≠ 0 ∧ f = X^5*(X^l+C d) := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand ho.pp] at hf
    exact hf
  have hd : L.natDegree = 1 := by rw [← Opposite.masses_total,hl]; rfl
  refine ⟨L.coeff 0,by rw [coeff_zero_eq_eval_zero]; exact ho.nz,?_⟩
  have he : L = X+C (L.coeff 0) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd.le]
    rw [show L.coeff 1 = 1 by rw [← hd,hm.coeff_natDegree],map_one,one_mul]
  rw [ho.split]
  conv_lhs => rw [he]
  rw [map_add,expand_X,expand_C]

variable [CharZero K]

theorem alternative (h : Face 2 3 12 3 24 P Q f J)
    (hz : f.rootMultiplicity z = 9) (hi : Index 2 3 12 57 P Q f i) (hn : i ≠ 52) :
    i = 32 ∧ ∃ U V H : Plane K, ∃ L : K[X],
      Shifts 2 3 3 9 (center z P) (center z Q) U V ∧ Chart U V 2 3 12 3 9 ∧
      Tie U V 2 3 9 5 4 ∧ Cut 2 3 12 3 9 5 4 3 7 ∧ Split U V H 2 3 9 5 4 ∧
      (col H).rootMultiplicity 0 = 5 ∧ Orbits (GD.unitLeading (col H)) L 4 5 ∧
      Opposite.masses L = [1] := by
  obtain ⟨U,V,H,a,b,d,e,L,path,g,t,c,s,ho,hl⟩ :=
    hi.choices hz (h.chart hz (by decide)) (n := 12) (fun _ _ ht _ => ht) approach.direct
  have hu := of_decide_eq_true (List.all_eq_true.mp
    (filtered ⟨i,Nat.lt_succ_of_le hi.bound⟩) _ hl)
  change i = 52 ∨ i = 32 ∧ _ at hu
  obtain ⟨he,hw⟩ := hu.resolve_left hn
  rw [Choice.mk.injEq] at hw
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl'⟩ := hw
  rw [h₀] at ho
  exact ⟨he,U,V,H,L,path,g,t,c,s,h₀,ho,hl'⟩

end J2.CoupledNines
