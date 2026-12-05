import LeanVerify.Transitions
namespace LeanVerify
def enclavex_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= enclavex_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
