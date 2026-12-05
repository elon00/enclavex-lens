import LeanVerify.Invariants
namespace LeanVerify
theorem enclavex_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : enclavex_lensMint st amt val = none := by
  simp [enclavex_lensMint, hLock]

theorem enclavex_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * enclavex_lensUnitCostWei) : enclavex_lensMint st amt val = none := by
  unfold enclavex_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem enclavex_lens_zero_owner_rejected (st : ContractState) :
    enclavex_lensAcceptOwner st 0 = none := by
  simp [enclavex_lensAcceptOwner]
end LeanVerify
