module

public import J2.Seven360.Cert.Block95

/-! # The verified certificate forces every parameter to vanish -/

@[expose] public section
namespace J2.Seven360.Cert
open Polynomial Check.Packed

open Cell

variable {K : Type*} [Field K] [CharP K 17] {x t z y a d b c l : K}

theorem rank (h : Known x t z y a d b c l db19) : a = 0 ∧ d = 0 ∧ b = 0 ∧ c = 0 ∧ l = 0 := by
  have h := derive20 h
  have h := derive32 h
  have h := derive40 h
  have h := derive47 h
  have h := derive53 h
  have h := derive59 h
  have h := derive64 h
  have h := derive69 h
  have h := derive73 h
  have h := derive77 h
  have h := derive81 h
  have h := derive85 h
  have h := derive89 h
  have h := derive92 h
  have h := derive95 h
  have ha := h r92 (by simp only [db96,db95,db94,db93,db92,List.mem_cons]; tauto)
  have hd := h r93 (by simp only [db96,db95,db94,db93,List.mem_cons]; tauto)
  have hb := h r94 (by simp only [db96,db95,db94,List.mem_cons]; tauto)
  have hc := h r95 (by simp only [db96,db95,List.mem_cons]; tauto)
  have hl := h r96 (List.mem_cons_self ..)
  simpa [Sat,r92,r93,r94,r95,r96] using And.intro ha (And.intro hd (And.intro hb (And.intro hc hl)))

end J2.Seven360.Cert
