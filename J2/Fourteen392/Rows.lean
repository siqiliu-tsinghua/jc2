module

public import J2.Fourteen392.Lead
public import J2.Orbit360.System
public import J2.Orbit360.Wiring
public import J2.Check.Relation

/-! # 正规化后的两点共用局部系数方程。第四阶差保存在 li 0 0。 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Check Orbit360 Orbit360.Board
variable {K : Type*} [Field K] {E G U : Plane K} {F : K[X]}
    {J z p e d : K} {σ : ℕ → K} {n : ℕ}

def panelRows : System := fun n k =>
  if n ≤ 4 then
    if k < 12 then jacobian n k
    else if k < 16 then product pi ui n (k-12) qi
    else if k < 22 then product pi pi n (k-16) hi
    else if k < 28 then product qi qi n (k-22) bi
    else if k = 40 then equation (scalar fi fi n fun _ => 1) (si n)
    else if k = 41 then equation (scalar fi si n fun _ => 1) (pi n 0)
    else if k = 42 then equation (scalar fi (pi · 0) n fun _ => 1) (qi n 0)
    else if k = 44 then equation ((mix bi qi n n fun _ _ => 1) ++ (mix hi hi n n fun _ _ => -1))
      (if n = 4 then li 0 0 else 0)
    else if n = 0 then origins k else []
  else []

theorem Panel.wiring (h : Panel E G U J d F) (L : Plane K) (z p e : K) :
    Reads (wires (data E G U L 0 F 0 J z p e)) E G U L 0 F 0 J z p e := by
  constructor
  · intro i hn j
    rw [pi]
    split
    · rw [get_row hn (by omega),Board.row,ite_eq_left (by omega)]
    rw [h.left _ _ (by omega)]; simp [value]
  · intro i hn j
    rw [qi]
    split
    · rw [get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_left (by omega)]
      congr 1; omega
    rw [h.right _ _ (by omega)]; simp [value]
  · intro i hn j hj
    rw [ui,get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [li,get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [ai,get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [hi,get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [bi,get_row hn (by omega),Board.row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn
    rw [fi,get_row hn (by decide)]; rfl
  · intro i hn
    rw [si,get_row hn (by decide)]; rfl
  · intro i hn
    rw [di]
    split
    · rw [get_row hn (by decide)]; rfl
    rw [show i = 4 by omega]; simp [value]
  · rw [Board.jac,get_slot _ (by decide) (by decide)]; rfl
  · rw [key,get_slot _ (by decide) (by decide)]; rfl
  · rw [param,get_slot _ (by decide) (by decide)]; rfl
  · rw [defect,get_slot _ (by decide) (by decide)]; rfl

theorem jac_panel (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e)
    (hp : Panel E G U J d F) (hn : n ≤ 4) (k : ℕ) :
    rowValue σ (jacobian n k) = 0 := by
  rw [Board.jacobian,equation_value,mix_value
    (P := E) (fun i hi j _ => h.left i (by omega) j)
    (Q := G) (fun i hi j _ => h.right i (by omega) j)]
  have he := hp.jac n k
  unfold Orbit360.bracket at he
  push_cast at he ⊢
  rw [he]
  split
  · rw [h.jv,sub_self]
  simp [value]

variable [CharZero K]

set_option maxHeartbeats 1200000 in
theorem panel_solution (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hp : Panel E G U J d F)
    (hl : Lead E G J z p e) (hf : F.coeff 0 = 1) :
    Solution σ panelRows := by
  intro n k
  rw [panelRows]
  by_cases hn : n ≤ 4
  swap
  · rw [ite_eq_right hn];rfl
  rw [ite_eq_left hn]
  by_cases a0 : k < 12
  · rw [ite_eq_left a0]
    exact jac_panel h hp hn _
  rw [ite_eq_right a0]
  by_cases a1 : k < 16
  · rw [ite_eq_left a1]
    rw [Board.product,equation_value,mix_unit (P := E) (Q := U)
      (fun i hi j hj => h.left _ (by omega) _) (fun i hi j hj => h.first _ (by omega) _ (by omega)),
      h.right _ hn,Int.cast_one,one_mul,hp.first n hn _ (by omega),sub_self]
  rw [ite_eq_right a1]
  by_cases a2 : k < 22
  · rw [ite_eq_left a2]
    rw [Board.product,equation_value,mix_unit (P := E) (Q := E)
      (fun i hi j hj => h.left _ (by omega) _) (fun i hi j hj => h.left _ (by omega) _),
      h.power _ hn _ (by omega),Int.cast_one,one_mul,sq,sub_self]
  rw [ite_eq_right a2]
  by_cases a3 : k < 28
  · rw [ite_eq_left a3]
    rw [Board.product,equation_value,mix_unit (P := G) (Q := G)
      (fun i hi j hj => h.right _ (by omega) _) (fun i hi j hj => h.right _ (by omega) _),
      h.square _ hn _ (by omega),Int.cast_one,one_mul,sq,sub_self]
  rw [ite_eq_right a3]
  have h₁ (i) (hi : i ≤ n) : value σ (fi i) = F.coeff i := h.base _ (by omega)
  have h₂ (i) (hi : i ≤ n) : value σ (pi i 0) = (F^3).coeff i :=
    (h.left _ (by omega) _).trans (hp.firstColumn _)
  by_cases a6 : k = 40
  · rw [ite_eq_left a6]
    rw [equation_value,scalar_unit h₁ h₁,h.quad _ hn,sq,sub_self]
  rw [ite_eq_right a6]
  by_cases a7 : k = 41
  · rw [ite_eq_left a7]
    rw [equation_value,scalar_unit h₁ (B := F^2) (fun i hi => h.quad _ (by omega)),
      h₂ n le_rfl,← pow_succ',sub_self]
  rw [ite_eq_right a7]
  by_cases a8 : k = 42
  · rw [ite_eq_left a8]
    rw [equation_value,scalar_unit h₁ h₂,h.right _ hn,hp.secondColumn,← pow_succ',sub_self]
  rw [ite_eq_right a8]
  by_cases a10 : k = 44
  · rw [ite_eq_left a10,equation_value]
    rw [show ∀ r s, rowValue σ (r++s) = rowValue σ r + rowValue σ s by
      intros; simp [rowValue],mix_unit (P := G^2) (Q := G)
        (fun i hi j hj => h.square _ (by omega) _ (by omega)) (fun i hi j hj => h.right _ (by omega) _),
      mix_unit (P := E^2) (Q := E^2)
        (fun i hi j hj => h.power _ (by omega) _ (by omega))
        (fun i hi j hj => h.power _ (by omega) _ (by omega)),
      ← pow_succ,← pow_add]
    by_cases h4 : n = 4
    · subst n
      rw [ite_eq_left rfl,h.second _ (by decide) _ (by decide),
        show entry (vertical (C d)) 0 0 = d by rw [entry,← border_coeff,border_vertical,coeff_C_zero]]
      norm_num
      linear_combination hp.fourth
    rw [ite_eq_right h4,hp.diagonal _ (by omega)]
    simp [value]
  rw [ite_eq_right a10]
  by_cases a12 : n = 0
  · rw [ite_eq_left a12]
    exact h.start hl hf _
  rw [ite_eq_right a12]
  rfl

end J2.Fourteen392
