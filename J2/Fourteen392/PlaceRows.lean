module

public import J2.Fourteen392.Place

/-! # 由近组位置方程得到一元或三元方程

由 tools/certificates/generate392_place.py 生成。每组行运算用内核验证。
-/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Check

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

variable {K : Type*} [Field K] [CharP K 29] {σ : ℕ → K} {L : K[X]}

namespace Single

def row1 : Check.Sum := [(1,-11),(2^1,26),(7^1,31)]
def row2 : Check.Sum := [(2^1,-8),(7^1,-13),(11^1,33),(2^1*7^1,28)]
def row3 : Check.Sum := [(11^1,-15),(13^1,35),(2^1*7^1,-10),(2^1*11^1,30)]
def row4 : Check.Sum := [(13^1,-17),(17^1,37),(2^1*11^1,-12),(2^1*13^1,32)]
def row5 : Check.Sum := [(17^1,-19),(19^1,39),(2^1*13^1,-14),(2^1*17^1,34)]
def row6 : Check.Sum := [(19^1,-21),(2^1*17^1,-16),(2^1*19^1,36)]

def input : List Check.Sum := [row6,row5,row4,row3,row2,row1]
def list0 := input
def eq1 : Check.Sum := [(1,20),(2,16),(7,-1)]
def list1 := eq1 :: list0
theorem ok1 : modProof 29 list0 (0,0,eq1) [(5,1,14)] = true := by decide +kernel

def eq2 : Check.Sum := [(1,7),(2,1),(4,4),(11,-1)]
def list2 := eq2 :: list1
theorem ok2 : modProof 29 list1 (0,0,eq2) [(5,1,7),(0,1,25),(0,2,22)] = true := by decide +kernel

def eq3 : Check.Sum := [(1,3),(2,25),(4,22),(8,9),(13,-1)]
def list3 := eq3 :: list2
theorem ok3 : modProof 29 list2 (0,0,eq3) [(5,1,24),(0,1,17),(0,2,24),(1,2,21)] = true := by decide +kernel

def eq4 : Check.Sum := [(1,10),(2,19),(4,28),(8,6),(16,22),(17,-1)]
def list4 := eq4 :: list3
theorem ok4 : modProof 29 list3 (0,0,eq4) [(5,1,18),(0,1,13),(0,2,25),(1,2,16)] = true := by decide +kernel

def eq5 : Check.Sum := [(1,19),(2,15),(4,12),(8,5),(16,5),(19,-1),(32,18)]
def list5 := eq5 :: list4
theorem ok5 : modProof 29 list4 (0,0,eq5) [(5,1,26),(0,1,28),(0,2,14),(1,2,13)] = true := by decide +kernel

def eq6 : Check.Sum := [(1,26),(2,14),(4,11),(8,27),(16,9),(32,12),(64,4)]
def list6 := eq6 :: list5
theorem ok6 : modProof 29 list5 (0,0,eq6) [(5,1,12),(0,1,9),(0,2,26),(1,2,11)] = true := by decide +kernel

def base : List Check.Sum := [eq6]

theorem recurrence (h : Zeroes σ input) : Zeroes σ base := by
  have h := step h ok1
  have h := step h ok2
  have h := step h ok3
  have h := step h ok4
  have h := step h ok5
  have h := step h ok6
  intro f hf
  exact h f (show f ∈ base ++ list5 from List.mem_append_left _ hf)

theorem data (h : Positions 1 5 L) :
    ∃ σ : ℕ → K, σ 2 = L.coeff 0 ∧ Zeroes σ base := by
  obtain ⟨D,κ,hm,hd,_,hh⟩ := h.base
  have hl := h.degree
  have hf : L.coeff 1 = 1 := by rw [← hl,coeff_natDegree,h.monic.leadingCoeff]
  have hg : D.coeff 5 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hf' (j) (hj : 1 < j) : L.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' (j) (hj : 5 < j) : D.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  let σ : ℕ → K := fun i =>
    if i = 2 then L.coeff 0 else
    if i = 7 then D.coeff 4 else
    if i = 11 then D.coeff 3 else
    if i = 13 then D.coeff 2 else
    if i = 17 then D.coeff 1 else
    D.coeff 0
  refine ⟨σ,rfl,recurrence ?_⟩
  have h0 : Zeroes σ [] := by simp [Zeroes]
  have he : Check.eval σ row1 = 0 := by
    have hr := paired_layer hh 5
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf',hg'] at hr
    simp only [row1,Check.eval,value_one,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [σ]
    linear_combination hr
  have h1 := h0.cons he
  have he : Check.eval σ row2 = 0 := by
    have hr := paired_layer hh 4
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf'] at hr
    simp only [row2,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11)]
    norm_num [σ]
    linear_combination hr
  have h2 := h1.cons he
  have he : Check.eval σ row3 = 0 := by
    have hr := paired_layer hh 3
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row3,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13)]
    norm_num [σ]
    linear_combination hr
  have h3 := h2.cons he
  have he : Check.eval σ row4 = 0 := by
    have hr := paired_layer hh 2
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row4,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17)]
    norm_num [σ]
    linear_combination hr
  have h4 := h3.cons he
  have he : Check.eval σ row5 = 0 := by
    have hr := paired_layer hh 1
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row5,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19)]
    norm_num [σ]
    linear_combination hr
  have h5 := h4.cons he
  have he : Check.eval σ row6 = 0 := by
    have hr := paired_layer hh 0
    norm_num [layer,Finset.sum_range_succ,hf] at hr
    simp only [row6,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19)]
    norm_num [σ]
    linear_combination hr
  have h6 := h5.cons he
  exact h6

end Single

namespace Three

def row1 : Check.Sum := [(1,-11),(2^1,26),(7^1,31)]
def row2 : Check.Sum := [(2^1,-8),(3^1,23),(7^1,-13),(11^1,33),(2^1*7^1,28)]
def row3 : Check.Sum := [(3^1,-5),(5^1,20),(11^1,-15),(13^1,35),(2^1*7^1,-10),(3^1*7^1,25),(2^1*11^1,30)]
def row4 : Check.Sum := [(5^1,-2),(13^1,-17),(17^1,37),(3^1*7^1,-7),(2^1*11^1,-12),(2^1*13^1,32),(3^1*11^1,27),(5^1*7^1,22)]
def row5 : Check.Sum := [(17^1,-19),(19^1,39),(2^1*13^1,-14),(3^1*11^1,-9),(2^1*17^1,34),(5^1*7^1,-4),(3^1*13^1,29),(5^1*11^1,24)]
def row6 : Check.Sum := [(19^1,-21),(23^1,41),(2^1*17^1,-16),(2^1*19^1,36),(3^1*13^1,-11),(3^1*17^1,31),(5^1*11^1,-6),(5^1*13^1,26)]
def row7 : Check.Sum := [(23^1,-23),(29^1,43),(2^1*19^1,-18),(2^1*23^1,38),(3^1*17^1,-13),(3^1*19^1,33),(5^1*13^1,-8),(5^1*17^1,28)]
def row8 : Check.Sum := [(29^1,-25),(31^1,45),(2^1*23^1,-20),(3^1*19^1,-15),(2^1*29^1,40),(3^1*23^1,35),(5^1*17^1,-10),(5^1*19^1,30)]
def row9 : Check.Sum := [(31^1,-27),(2^1*29^1,-22),(2^1*31^1,42),(3^1*23^1,-17),(3^1*29^1,37),(5^1*19^1,-12),(5^1*23^1,32)]
def row10 : Check.Sum := [(2^1*31^1,-24),(3^1*29^1,-19),(3^1*31^1,39),(5^1*23^1,-14),(5^1*29^1,34)]
def row11 : Check.Sum := [(3^1*31^1,-21),(5^1*29^1,-16),(5^1*31^1,36)]

def input : List Check.Sum := [row11,row10,row9,row8,row7,row6,row5,row4,row3,row2,row1]
def list0 := input
def eq1 : Check.Sum := [(1,20),(2,16),(7,-1)]
def list1 := eq1 :: list0
theorem ok1 : modProof 29 list0 (0,0,eq1) [(10,1,14)] = true := by decide +kernel

def eq2 : Check.Sum := [(1,7),(2,1),(3,16),(4,4),(11,-1)]
def list2 := eq2 :: list1
theorem ok2 : modProof 29 list1 (0,0,eq2) [(10,1,7),(0,1,25),(0,2,22)] = true := by decide +kernel

def eq3 : Check.Sum := [(1,3),(2,25),(3,1),(4,22),(5,16),(6,8),(8,9),(13,-1)]
def list3 := eq3 :: list2
theorem ok3 : modProof 29 list2 (0,0,eq3) [(10,1,24),(0,1,17),(0,2,24),(1,2,21),(1,3,20)] = true := by decide +kernel

def eq4 : Check.Sum := [(1,10),(2,19),(3,25),(4,28),(5,1),(6,15),(8,6),(9,4),(10,8),(12,27),(16,22),(17,-1)]
def list4 := eq4 :: list3
theorem ok4 : modProof 29 list3 (0,0,eq4) [(10,1,18),(0,1,13),(0,2,25),(1,2,16),(1,3,22),(2,3,19),(2,5,19)] = true := by decide +kernel

def eq5 : Check.Sum := [(1,19),(2,15),(3,19),(4,12),(5,25),(6,27),(8,5),(9,22),(10,15),(12,18),(15,8),(16,5),(18,27),(19,-1),(20,27),(24,1),(32,18)]
def list5 := eq5 :: list4
theorem ok5 : modProof 29 list4 (0,0,eq5) [(10,1,26),(0,1,28),(0,2,14),(1,2,13),(2,3,27),(2,5,15),(3,5,12)] = true := by decide +kernel

def eq6 : Check.Sum := [(1,26),(2,14),(3,15),(4,11),(5,19),(6,24),(8,27),(9,28),(10,27),(12,15),(15,15),(16,9),(18,18),(20,18),(23,-1),(24,20),(25,4),(27,9),(30,25),(32,12),(36,16),(40,1),(48,3),(64,4)]
def list6 := eq6 :: list5
theorem ok6 : modProof 29 list5 (0,0,eq6) [(10,1,12),(0,1,9),(0,2,26),(1,2,11),(1,3,24),(2,3,13),(2,5,22),(3,5,15)] = true := by decide +kernel

def eq7 : Check.Sum := [(1,22),(2,10),(3,14),(4,18),(5,15),(6,22),(8,3),(9,12),(10,24),(12,23),(15,27),(16,8),(18,15),(20,15),(24,7),(25,22),(27,6),(29,-1),(30,7),(32,10),(36,1),(40,20),(45,27),(48,2),(50,27),(54,1),(60,3),(64,22),(72,6),(80,3),(96,24),(128,14)]
def list7 := eq7 :: list6
theorem ok7 : modProof 29 list6 (0,0,eq7) [(10,1,2),(0,1,12),(0,2,18),(1,2,22),(1,3,8),(2,3,3),(2,5,27),(3,5,13)] = true := by decide +kernel

def eq8 : Check.Sum := [(1,9),(2,4),(3,10),(4,17),(5,14),(6,7),(8,26),(9,11),(10,22),(12,9),(15,24),(16,17),(18,23),(20,23),(24,3),(25,28),(27,5),(30,1),(31,-1),(32,25),(36,25),(40,7),(45,18),(48,21),(50,18),(54,20),(60,2),(64,28),(72,4),(75,27),(80,2),(81,22),(90,3),(96,16),(100,16),(108,6),(120,12),(128,19),(144,2),(160,24),(192,11),(256,23)]
def list8 := eq8 :: list7
theorem ok8 : modProof 29 list7 (0,0,eq8) [(10,1,9),(0,1,7),(0,2,12),(1,2,23),(1,3,25),(2,3,10),(2,5,9),(3,5,26)] = true := by decide +kernel

def eq9 : Check.Sum := [(1,28),(2,28),(3,4),(4,1),(5,10),(6,5),(8,2),(9,18),(10,7),(12,20),(15,22),(16,12),(18,9),(20,9),(24,10),(25,12),(27,27),(30,17),(32,6),(36,19),(40,3),(45,15),(48,9),(50,15),(54,7),(60,21),(64,12),(72,13),(75,18),(80,21),(81,5),(90,2),(96,23),(100,1),(108,4),(120,8),(125,9),(128,11),(135,1),(144,11),(150,3),(160,16),(162,3),(180,18),(192,17),(200,6),(216,22),(240,4),(256,25),(288,4),(320,11),(384,10),(512,14)]
def list9 := eq9 :: list8
theorem ok9 : modProof 29 list8 (0,0,eq9) [(10,1,8),(0,1,16),(0,2,17),(1,2,27),(1,3,6),(2,3,9),(2,5,24),(3,5,20)] = true := by decide +kernel

def eq10 : Check.Sum := [(2,13),(3,28),(4,7),(5,4),(6,2),(8,24),(9,17),(10,5),(12,6),(15,7),(16,21),(18,20),(20,20),(24,19),(25,11),(27,3),(30,18),(32,23),(36,15),(40,10),(45,23),(48,1),(50,23),(54,3),(60,9),(64,11),(72,18),(75,15),(80,9),(81,9),(90,21),(96,14),(100,25),(108,13),(120,26),(125,6),(128,13),(135,20),(144,14),(150,2),(160,23),(162,2),(180,12),(192,19),(200,4),(216,5),(225,16),(240,22),(243,18),(250,1),(256,16),(270,12),(288,22),(300,18),(320,17),(324,2),(360,8),(384,26),(400,2),(432,26),(480,8),(512,19),(576,6),(640,10),(768,10),(1024,4)]
def list10 := eq10 :: list9
theorem ok10 : modProof 29 list9 (0,0,eq10) [(10,1,13),(0,2,21),(1,2,7),(1,3,14),(2,3,14),(2,5,7),(3,5,21)] = true := by decide +kernel

def eq11 : Check.Sum := [(3,13),(4,25),(5,28),(6,14),(8,23),(9,1),(10,2),(12,14),(15,5),(16,20),(18,6),(20,6),(24,26),(25,18),(27,26),(30,11),(32,4),(36,14),(40,19),(45,9),(48,28),(50,9),(54,10),(60,1),(64,18),(72,2),(75,23),(80,1),(81,8),(90,9),(96,8),(100,19),(108,18),(120,7),(125,5),(128,24),(135,7),(144,6),(150,21),(160,14),(162,21),(180,10),(192,4),(200,13),(216,9),(225,1),(240,28),(243,12),(250,20),(256,11),(270,8),(288,28),(300,12),(320,19),(324,11),(360,15),(375,1),(384,12),(400,11),(405,3),(432,27),(450,18),(480,15),(486,24),(500,6),(512,11),(540,8),(576,4),(600,8),(640,26),(648,26),(720,20),(768,26),(800,4),(864,12),(960,12),(1024,22),(1152,11),(1280,10),(1536,11),(2048,18)]
def list11 := eq11 :: list10
theorem ok11 : modProof 29 list10 (0,0,eq11) [(10,1,25),(0,1,8),(0,2,19),(1,2,17),(1,3,10),(2,3,26),(2,5,1),(3,5,6)] = true := by decide +kernel

def base : List Check.Sum := [eq11,eq10,eq9]

theorem recurrence (h : Zeroes σ input) : Zeroes σ base := by
  have h := step h ok1
  have h := step h ok2
  have h := step h ok3
  have h := step h ok4
  have h := step h ok5
  have h := step h ok6
  have h := step h ok7
  have h := step h ok8
  have h := step h ok9
  have h := step h ok10
  have h := step h ok11
  intro f hf
  exact h f (show f ∈ base ++ list8 from List.mem_append_left _ hf)

theorem data (h : Positions 3 8 L) :
    ∃ σ : ℕ → K, σ 2 = L.coeff 2 ∧ σ 3 = L.coeff 1 ∧ σ 5 = L.coeff 0 ∧ Zeroes σ base := by
  obtain ⟨D,κ,hm,hd,_,hh⟩ := h.base
  have hl := h.degree
  have hf : L.coeff 3 = 1 := by rw [← hl,coeff_natDegree,h.monic.leadingCoeff]
  have hg : D.coeff 8 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hf' (j) (hj : 3 < j) : L.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' (j) (hj : 8 < j) : D.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  let σ : ℕ → K := fun i =>
    if i = 2 then L.coeff 2 else
    if i = 3 then L.coeff 1 else
    if i = 5 then L.coeff 0 else
    if i = 7 then D.coeff 7 else
    if i = 11 then D.coeff 6 else
    if i = 13 then D.coeff 5 else
    if i = 17 then D.coeff 4 else
    if i = 19 then D.coeff 3 else
    if i = 23 then D.coeff 2 else
    if i = 29 then D.coeff 1 else
    D.coeff 0
  refine ⟨σ,rfl,rfl,rfl,recurrence ?_⟩
  have h0 : Zeroes σ [] := by simp [Zeroes]
  have he : Check.eval σ row1 = 0 := by
    have hr := paired_layer hh 10
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf',hg'] at hr
    simp only [row1,Check.eval,value_one,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [σ]
    linear_combination hr
  have h1 := h0.cons he
  have he : Check.eval σ row2 = 0 := by
    have hr := paired_layer hh 9
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf',hg'] at hr
    simp only [row2,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11)]
    norm_num [σ]
    linear_combination hr
  have h2 := h1.cons he
  have he : Check.eval σ row3 = 0 := by
    have hr := paired_layer hh 8
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf',hg'] at hr
    simp only [row3,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13)]
    norm_num [σ]
    linear_combination hr
  have h3 := h2.cons he
  have he : Check.eval σ row4 = 0 := by
    have hr := paired_layer hh 7
    norm_num [layer,Finset.sum_range_succ,hf,hg,hf'] at hr
    simp only [row4,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17)]
    norm_num [σ]
    linear_combination hr
  have h4 := h3.cons he
  have he : Check.eval σ row5 = 0 := by
    have hr := paired_layer hh 6
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row5,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19)]
    norm_num [σ]
    linear_combination hr
  have h5 := h4.cons he
  have he : Check.eval σ row6 = 0 := by
    have hr := paired_layer hh 5
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row6,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23)]
    norm_num [σ]
    linear_combination hr
  have h6 := h5.cons he
  have he : Check.eval σ row7 = 0 := by
    have hr := paired_layer hh 4
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row7,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29)]
    norm_num [σ]
    linear_combination hr
  have h7 := h6.cons he
  have he : Check.eval σ row8 = 0 := by
    have hr := paired_layer hh 3
    norm_num [layer,Finset.sum_range_succ,hf,hf'] at hr
    simp only [row8,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31)]
    norm_num [σ]
    linear_combination hr
  have h8 := h7.cons he
  have he : Check.eval σ row9 = 0 := by
    have hr := paired_layer hh 2
    norm_num [layer,Finset.sum_range_succ,hf] at hr
    simp only [row9,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31)]
    norm_num [σ]
    linear_combination hr
  have h9 := h8.cons he
  have he : Check.eval σ row10 = 0 := by
    have hr := paired_layer hh 1
    norm_num [layer,Finset.sum_range_succ,] at hr
    simp only [row10,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31)]
    norm_num [σ]
    linear_combination hr
  have h10 := h9.cons he
  have he : Check.eval σ row11 = 0 := by
    have hr := paired_layer hh 0
    norm_num [layer,Finset.sum_range_succ,] at hr
    simp only [row11,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31)]
    norm_num [σ]
    linear_combination hr
  have h11 := h10.cons he
  exact h11

end Three

end J2.Fourteen392.Place
