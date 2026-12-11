module

public import Forms.Model.Remote

public section
namespace Forms.Model

theorem Api.scope_contains_request
  {endpoint : Type}
  [FinEnum endpoint]
  [Api endpoint]
  (call : Api.Call endpoint)
  : (Api.scope call.named).contains call.request = true := by
  simp [Api.scope, Api.Call.request, RequestScope.contains, Api.path_matches]

end Forms.Model
