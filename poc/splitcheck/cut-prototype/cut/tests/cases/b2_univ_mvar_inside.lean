import CutTool
cut_record in
theorem t : True := by
  have h : ∀ (β : Sort _) (b : β), b = b := cut% 0
  trivial
