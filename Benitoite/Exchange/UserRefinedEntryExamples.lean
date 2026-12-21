import Benitoite.Exchange.CheckInput

/-! # 利用者の篩型と呼び出しの結果を読む交換の例

入力の字面はSyntaxとRefinedJsonの定義から書き、同じ入力を復号・準備・実入口へ渡す。
-/
namespace Benitoite.Exchange.UserRefinedEntryExamples
open Lean CheckInput
open Benitoite.Release.Refinement.Surface
set_option maxHeartbeats 4000000

private def summaryJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"nonemptySummary","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"effs":[],"ranges":[]}},"labels":["value"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"id (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[[false,false]],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":0}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[[false,false]],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":0}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"nonemptySummary","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"nonemptySummary","functions":[],"impls":[]},"operators":[]}
"#

private def localJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"localResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"localResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"localResult","functions":[],"impls":[]},"operators":[]}
"#

private def nonvalueJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"nonvalueResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"block":{"body":{"last":{"expr":{"local":{"index":0}}}}}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"nonvalueResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"nonvalueResult","functions":[],"impls":[]},"operators":[]}
"#

private def escapingJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"escapingResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"block":{"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}}}}}}}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"escapingResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"escapingResult","functions":[],"impls":[]},"operators":[]}
"#

private def lengthMapJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"lengthMapNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"call":{"callee":{"primName":{"name":"List.length","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"call":{"callee":{"funName":{"name":"fn:103","tys":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"effs":[[]],"ranges":[]}},"labels":["xs","f"],"positions":[0,1],"args":[{"local":{"index":1}},{"local":{"index":0}}]}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"lengthMapNonvalue","prims":[{"name":"List.length","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"lengthMapNonvalue","functions":[{"name":"fn:103","bodyKey":"%List.map.refined","header":{"tparams":[[false,false],[false,false]],"tparamKinds":["value","value"],"neffs":1,"effParams":[{"noFail":false}],"names":["xs","f"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"fn":{"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":1}},"eff":[{"rho":{"index":0}}]}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":1}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[{"rho":{"index":0}}],"rangeParams":[],"proofSteps":null},"dictParams":[]}],"impls":[]},"operators":[]}
"#

private def lengthMapLocalJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"lengthMapLocal","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:103","tys":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"effs":[[]],"ranges":[]}},"labels":["xs","f"],"positions":[0,1],"args":[{"local":{"index":1}},{"local":{"index":0}}]}},"rest":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.length","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"lengthMapLocal","prims":[{"name":"List.length","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"lengthMapLocal","functions":[{"name":"fn:103","bodyKey":"%List.map.refined","header":{"tparams":[[false,false],[false,false]],"tparamKinds":["value","value"],"neffs":1,"effParams":[{"noFail":false}],"names":["xs","f"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"fn":{"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":1}},"eff":[{"rho":{"index":0}}]}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":1}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[{"rho":{"index":0}}],"rangeParams":[],"proofSteps":null},"dictParams":[]}],"impls":[]},"operators":[]}
"#

private def fallbackJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"fallbackResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":1},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"discard":{"expr":{"pipe":{"lhs":{"literal":{"value":{"integer":{"value":1}}}},"rhs":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}}}},"rest":{"last":{"expr":{"local":{"index":0}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":1},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"fallbackResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"fallbackResult","functions":[],"impls":[]},"operators":[]}
"#

private def clampExpressionJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"scalarClampRefined","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"ite":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"literal":{"value":{"integer":{"value":0}}}},"rhs":{"local":{"index":0}}}},"yes":{"last":{"expr":{"ite":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"local":{"index":0}},"rhs":{"literal":{"value":{"integer":{"value":9}}}}}},"yes":{"last":{"expr":{"returnE":{"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9}}}}}}}},"inner":{"local":{"index":0}}}}}},"no":{"last":{"expr":{"returnE":{"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9}}}}}}}},"inner":{"literal":{"value":{"integer":{"value":9}}}}}}}}}}}},"no":{"last":{"expr":{"returnE":{"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9}}}}}}}},"inner":{"literal":{"value":{"integer":{"value":0}}}}}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"scalarClampRefined","prims":[{"name":"%Integer.lessOrEqual.refined","tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["left","right"],"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Boolean"}},"predicate":{"or":{"left":{"and":{"left":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}},"right":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}},"right":{"and":{"left":{"not":{"argument":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}}}},"right":{"not":{"argument":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"scalarClampRefined","functions":[],"impls":[]},"operators":[{"op":"le","operand":{"base":{"name":"Integer"}},"name":"%Integer.lessOrEqual.refined"}]}
"#

private def clampOrdinaryJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"scalarClampStatementsOrdinary","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"local":{"index":2}},"rhs":{"local":{"index":0}}}},"yes":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"local":{"index":0}},"rhs":{"local":{"index":1}}}},"yes":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":0}}}}}}}},"rest":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":1}}}}}}}}}},"rest":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":2}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[{"path":[0,0,1,0],"index":1,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":9,"negative":0}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[1,1],[10,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":11}}}}}},"left":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"builtin":{"next":{"consume":{"next":{"closeAtom":{"positive":12,"negative":10}}}},"leaf":{"references":[],"predicate":{"compare":{"sort":"boolean","right":{"boolean":{"value":true}},"operation":"eq","left":{"boolean":{"value":true}}}},"lemma":"closed","arguments":[]}}}}},"left":{"consume":{"next":{"closeAtom":{"positive":11,"negative":10}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]},{"path":[0,0,1,0,1,0],"index":2,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":9,"negative":0}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[1,1],[12,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":13}}}}}},"left":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"builtin":{"next":{"consume":{"next":{"closeAtom":{"positive":14,"negative":10}}}},"leaf":{"references":[],"predicate":{"compare":{"sort":"boolean","right":{"boolean":{"value":true}},"operation":"eq","left":{"boolean":{"value":true}}}},"lemma":"closed","arguments":[]}}}}},"left":{"consume":{"next":{"closeAtom":{"positive":13,"negative":10}}}}}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[1,1],[12,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":13}}}}}},"left":{"consume":{"next":{"closeAtom":{"positive":10,"negative":12}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]},{"path":[0,0,1,0,1,0,1,0,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"builtin":{"next":{"consume":{"next":{"closeAtom":{"positive":12,"negative":7}}}},"leaf":{"references":[],"predicate":{"compare":{"sort":"boolean","right":{"boolean":{"value":true}},"operation":"eq","left":{"boolean":{"value":true}}}},"lemma":"closed","arguments":[]}}}}},"left":{"consume":{"next":{"builtin":{"next":{"consume":{"next":{"closeAtom":{"positive":12,"negative":7}}}},"leaf":{"references":[],"predicate":{"compare":{"sort":"boolean","right":{"boolean":{"value":true}},"operation":"eq","left":{"boolean":{"value":true}}}},"lemma":"closed","arguments":[]}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":9,"negative":7}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":7,"negative":9}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[10,1],[11,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":12}}}}}},"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[8,1],[11,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":12}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]},{"path":[0,0,1,0,1,1,0,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"closeLinear":{"index":9}}}},"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[4,1],[9,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":10}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"closeLinear":{"index":9}}}},"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[4,1],[9,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":10}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]},{"path":[0,0,1,1,0,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[4,1],[7,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":8}}}}}},"left":{"consume":{"next":{"closeLinear":{"index":7}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]}]},"builtins":{"group":"refinement_domains","name":"scalarClampStatementsOrdinary","prims":[{"name":"%Integer.lessOrEqual","tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["left","right"],"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Boolean"}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"scalarClampStatementsOrdinary","functions":[],"impls":[]},"operators":[{"op":"le","operand":{"base":{"name":"Integer"}},"name":"%Integer.lessOrEqual"}]}
"#

private def summaryBeyondJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"nonemptySummary","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"integer":{"value":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"effs":[],"ranges":[]}},"labels":["value"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"lt":{"left":{"integer":{"value":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}}}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"integer":{"value":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"id (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[[false,false]],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":0}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[[false,false]],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":0}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"nonemptySummary","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"nonemptySummary","functions":[],"impls":[]},"operators":[]}
"#

private def localBeyondJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"localResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"localResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"localResult","functions":[],"impls":[]},"operators":[]}
"#

private def nonvalueBeyondJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"nonvalueResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"block":{"body":{"last":{"expr":{"local":{"index":0}}}}}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"nonvalueResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"nonvalueResult","functions":[],"impls":[]},"operators":[]}
"#

private def escapingBeyondJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"escapingResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"block":{"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}}}}}}}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"lt":{"left":{"var":{"index":0}},"right":{"var":{"index":0}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"escapingResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"escapingResult","functions":[],"impls":[]},"operators":[]}
"#

private def clampStatementsNoCertificatesJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"scalarClampStatementsRefined","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"local":{"index":2}},"rhs":{"local":{"index":0}}}},"yes":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"op":"le","operand":{"base":{"name":"Integer"}},"lhs":{"local":{"index":0}},"rhs":{"local":{"index":1}}}},"yes":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":0}}}}}}}},"rest":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":1}}}}}}}}}},"rest":{"last":{"expr":{"returnE":{"ret":{"base":{"name":"Unit"}},"inner":{"local":{"index":2}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"scalarClampStatementsRefined","prims":[{"name":"%Integer.lessOrEqual.refined","tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["left","right"],"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Boolean"}},"predicate":{"or":{"left":{"and":{"left":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}},"right":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}},"right":{"and":{"left":{"not":{"argument":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}}}},"right":{"not":{"argument":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"scalarClampStatementsRefined","functions":[],"impls":[]},"operators":[{"op":"le","operand":{"base":{"name":"Integer"}},"name":"%Integer.lessOrEqual.refined"}]}
"#

private def clampRefinedJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"scalarClampStatementsRefined","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"lhs":{"local":{"index":2}},"op":"le","operand":{"base":{"name":"Integer"}},"rhs":{"local":{"index":0}}}},"yes":{"seq":{"expr":{"ifOnly":{"cond":{"binary":{"lhs":{"local":{"index":0}},"op":"le","operand":{"base":{"name":"Integer"}},"rhs":{"local":{"index":1}}}},"yes":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"refined":{"base":{"base":{"name":"Unit"}},"predicate":{"not":{"argument":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":2}}}}}}}}}}}}}},"rest":{"last":{"expr":{"returnE":{"inner":{"local":{"index":1}},"ret":{"refined":{"base":{"base":{"name":"Unit"}},"predicate":{"not":{"argument":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":1}}}}}}}}}}}}}}}},"rest":{"last":{"expr":{"returnE":{"inner":{"local":{"index":2}},"ret":{"base":{"name":"Unit"}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["low","high","r"],"params":[{"base":{"name":"Integer"}},{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"le":{"left":{"var":{"index":1}},"right":{"var":{"index":0}}}}}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"and":{"left":{"le":{"left":{"var":{"index":3}},"right":{"var":{"index":0}}}},"right":{"le":{"left":{"var":{"index":0}},"right":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[{"path":[0,0,1,0,1,0,1,0,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[7,1],[9,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":10}}}}}},"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[8,1],[9,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":10}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]}]},"builtins":{"group":"refinement_domains","name":"scalarClampStatementsRefined","prims":[{"name":"%Integer.lessOrEqual.refined","tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["left","right"],"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Boolean"}},"predicate":{"or":{"left":{"and":{"left":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}},"right":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}},"right":{"and":{"left":{"not":{"argument":{"compare":{"sort":"boolean","operation":"eq","left":{"var":{"index":0}},"right":{"boolean":{"value":true}}}}}},"right":{"not":{"argument":{"le":{"left":{"var":{"index":2}},"right":{"var":{"index":1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"scalarClampStatementsRefined","functions":[],"impls":[]},"operators":[{"op":"le","operand":{"base":{"name":"Integer"}},"name":"%Integer.lessOrEqual.refined"}]}
"#

private def appendNonvalueJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"appendNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"list":{"elem":{"base":{"name":"Integer"}}}},"expr":{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"block":{"body":{"last":{"expr":{"local":{"index":0}}}}}},{"literal":{"value":{"integer":{"value":1}}}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"appendNonvalue","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"appendNonvalue","functions":[],"impls":[]},"operators":[]}
"#

private def appendBaseJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"appendNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"list":{"elem":{"base":{"name":"Integer"}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"list":{"elem":{"base":{"name":"Integer"}}}},"expr":{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"block":{"body":{"last":{"expr":{"local":{"index":0}}}}}},{"literal":{"value":{"integer":{"value":1}}}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"list":{"elem":{"base":{"name":"Integer"}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"appendNonvalue","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"appendNonvalue","functions":[],"impls":[]},"operators":[]}
"#

private def appendValueJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"appendNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"local":{"index":0}},{"literal":{"value":{"integer":{"value":1}}}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"appendNonvalue","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"appendNonvalue","functions":[],"impls":[]},"operators":[]}
"#

private def tailAppendJson : String := r#"
{"input":{"dataTypes":[{"builtin":"option","package":"stdlib","name":"Option","typeName":"Option","isRecord":false,"extensible":false,"constructors":[["Option.None","None"],["Option.Some","Some"]]}],"group":"refinement_domains","name":"appendNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"data":{"name":"Option","args":[{"list":{"elem":{"base":{"name":"Integer"}}}}]}},"expr":{"call":{"callee":{"primName":{"name":"List.tail","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"local":{"index":0}},{"literal":{"value":{"integer":{"value":1}}}}]}}]}},"rest":{"last":{"expr":{"matchE":{"ret":{"base":{"name":"Unit"}},"scrutinee":{"local":{"index":0}},"arms":[{"mk":{"alts":[{"pat":{"con":{"name":"Option.None","args":[]}},"slots":[]}],"guard":null,"body":{"last":{"expr":{"literal":{"value":"unit"}}}}}},{"mk":{"alts":[{"pat":{"con":{"name":"Option.Some","args":["var"]}},"slots":[0]}],"guard":null,"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":3}}}}}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}}}}]}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"appendNonvalue","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"},{"name":"List.tail","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"tvar":{"index":0}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[{"builtin":"option","package":"stdlib","typeName":"Option","isRecord":false,"extensible":false,"name":"Option","ntys":1,"ctors":[{"constructorName":"None","fields":null,"name":"Option.None","args":[]},{"constructorName":"Some","fields":null,"name":"Option.Some","args":[{"tvar":{"index":0}}]}],"variances":["covariant"],"requirements":[],"publicBoundary":[]}],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"appendNonvalue","functions":[],"impls":[]},"operators":[]}
"#

private def tailAppendBaseJson : String := r#"
{"input":{"dataTypes":[{"builtin":"option","package":"stdlib","name":"Option","typeName":"Option","isRecord":false,"extensible":false,"constructors":[["Option.None","None"],["Option.Some","Some"]]}],"group":"refinement_domains","name":"appendNonvalue","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"data":{"name":"Option","args":[{"list":{"elem":{"base":{"name":"Integer"}}}}]}},"expr":{"call":{"callee":{"primName":{"name":"List.tail","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"local":{"index":0}},{"literal":{"value":{"integer":{"value":1}}}}]}}]}},"rest":{"last":{"expr":{"matchE":{"ret":{"base":{"name":"Unit"}},"scrutinee":{"local":{"index":0}},"arms":[{"mk":{"alts":[{"pat":{"con":{"name":"Option.None","args":[]}},"slots":[]}],"guard":null,"body":{"last":{"expr":{"literal":{"value":"unit"}}}}}},{"mk":{"alts":[{"pat":{"con":{"name":"Option.Some","args":["var"]}},"slots":[0]}],"guard":null,"body":{"bind":{"shadow":false,"ty":{"list":{"elem":{"base":{"name":"Integer"}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}}}}]}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"appendNonvalue","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"},{"name":"List.tail","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"tvar":{"index":0}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[{"builtin":"option","package":"stdlib","typeName":"Option","isRecord":false,"extensible":false,"name":"Option","ntys":1,"ctors":[{"constructorName":"None","fields":null,"name":"Option.None","args":[]},{"constructorName":"Some","fields":null,"name":"Option.Some","args":[{"tvar":{"index":0}}]}],"variances":["covariant"],"requirements":[],"publicBoundary":[]}],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"appendNonvalue","functions":[],"impls":[]},"operators":[]}
"#

private def tailAppendLocalJson : String := r#"
{"input":{"dataTypes":[{"builtin":"option","package":"stdlib","name":"Option","typeName":"Option","isRecord":false,"extensible":false,"constructors":[["Option.None","None"],["Option.Some","Some"]]}],"group":"refinement_domains","name":"tailAppendLocal","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"local":{"index":0}},{"literal":{"value":{"integer":{"value":1}}}}]}},"rest":{"bind":{"shadow":false,"ty":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"base":{"name":"Integer"}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.tail","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"matchE":{"ret":{"base":{"name":"Unit"}},"scrutinee":{"local":{"index":0}},"arms":[{"mk":{"alts":[{"pat":{"con":{"name":"Option.None","args":[]}},"slots":[]}],"guard":null,"body":{"last":{"expr":{"literal":{"value":"unit"}}}}}},{"mk":{"alts":[{"pat":{"con":{"name":"Option.Some","args":["var"]}},"slots":[0]}],"guard":null,"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":4}}}}}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}}}}]}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"tailAppendLocal","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"},{"name":"List.tail","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"tvar":{"index":0}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[{"builtin":"option","package":"stdlib","typeName":"Option","isRecord":false,"extensible":false,"name":"Option","ntys":1,"ctors":[{"constructorName":"None","fields":null,"name":"Option.None","args":[]},{"constructorName":"Some","fields":null,"name":"Option.Some","args":[{"tvar":{"index":0}}]}],"variances":["covariant"],"requirements":[],"publicBoundary":[]}],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"tailAppendLocal","functions":[],"impls":[]},"operators":[]}
"#

private def lengthMapLocalCertJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"lengthMapLocal","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:103","tys":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"effs":[[]],"ranges":[]}},"labels":["xs","f"],"positions":[0,1],"args":[{"local":{"index":1}},{"local":{"index":0}}]}},"rest":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.length","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[{"path":[0,0,1,1,1,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[2,1],[4,1],[6,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":7}}}}}},"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[3,1],[5,1],[6,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":7}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]}]},"builtins":{"group":"refinement_domains","name":"lengthMapLocal","prims":[{"name":"List.length","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"lengthMapLocal","functions":[{"name":"fn:103","bodyKey":"%List.map.refined","header":{"tparams":[[false,false],[false,false]],"tparamKinds":["value","value"],"neffs":1,"effParams":[{"noFail":false}],"names":["xs","f"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"fn":{"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":1}},"eff":[{"rho":{"index":0}}]}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":1}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[{"rho":{"index":0}}],"rangeParams":[],"proofSteps":null},"dictParams":[]}],"impls":[]},"operators":[]}
"#

private def tailAppendLocalCertJson : String := r#"
{"input":{"dataTypes":[{"builtin":"option","package":"stdlib","name":"Option","typeName":"Option","isRecord":false,"extensible":false,"constructors":[["Option.None","None"],["Option.Some","Some"]]}],"group":"refinement_domains","name":"tailAppendLocal","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":1}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.append","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs","x"],"positions":[0,1],"args":[{"local":{"index":0}},{"literal":{"value":{"integer":{"value":1}}}}]}},"rest":{"bind":{"shadow":false,"ty":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"base":{"name":"Integer"}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"expr":{"call":{"callee":{"primName":{"name":"List.tail","tys":[{"base":{"name":"Integer"}}],"effs":[],"ranges":[]}},"labels":["xs"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"matchE":{"ret":{"base":{"name":"Unit"}},"scrutinee":{"local":{"index":0}},"arms":[{"mk":{"alts":[{"pat":{"con":{"name":"Option.None","args":[]}},"slots":[]}],"guard":null,"body":{"last":{"expr":{"literal":{"value":"unit"}}}}}},{"mk":{"alts":[{"pat":{"con":{"name":"Option.Some","args":["var"]}},"slots":[0]}],"guard":null,"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":4}}}}}}}},"expr":{"local":{"index":0}},"rest":{"last":{"expr":{"literal":{"value":"unit"}}}}}}}}]}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}}],"ret":{"base":{"name":"Unit"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[{"path":[0,0,1,1,1,0,1,1,0,0],"index":0,"certificate":{"refute":{"proof":{"consume":{"next":{"consume":{"next":{"discardTodo":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"discardTodo":{"next":{"consume":{"next":{"discardTodo":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"cases":{"right":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[0,1],[2,1],[4,1],[8,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":9}}}}}},"left":{"consume":{"next":{"derive":{"step":{"combine":{"terms":[[1,1],[3,1],[5,1],[8,1]],"expected":{"coefficients":[0,0,0,0,0,0,0,0,0,0,0,0],"bound":-1}}},"next":{"closeLinear":{"index":9}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"left":{"consume":{"next":{"consume":{"next":{"discardTodo":{"next":{"consume":{"next":{"discardTodo":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"consume":{"next":{"closeAtom":{"positive":5,"negative":0}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},"actions":[]}]},"builtins":{"group":"refinement_domains","name":"tailAppendLocal","prims":[{"name":"List.append","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs","x"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"tvar":{"index":0}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":0}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"},{"name":"List.tail","tparams":[{"equality":false,"key":false,"ordered":false}],"tparamKinds":["value"],"neffs":0,"effParams":[],"names":["xs"],"params":[{"list":{"elem":{"tvar":{"index":0}}}}],"ret":{"refined":{"base":{"data":{"name":"Option","args":[{"list":{"elem":{"tvar":{"index":0}}}}]}},"predicate":{"and":{"left":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.None"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":0}}}}}},"right":{"or":{"left":{"not":{"argument":{"constructorIs":{"value":{"var":{"index":0}},"constructor":"Option.Some"}}}},"right":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"field":{"ref":{"owner":"Option","constructor":"Option.Some","position":0,"result":"list"},"receiver":{"var":{"index":0}}}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":1}}}},"right":{"integer":{"value":-1}}}}}}}}}}}},"eff":[],"kind":"pure","opEff":null,"classConstraints":[],"unconvertibleTypes":[],"rkinds":[],"shape":"untargeted"}],"effects":[],"resources":[],"dataDecls":[{"builtin":"option","package":"stdlib","typeName":"Option","isRecord":false,"extensible":false,"name":"Option","ntys":1,"ctors":[{"constructorName":"None","fields":null,"name":"Option.None","args":[]},{"constructorName":"Some","fields":null,"name":"Option.Some","args":[{"tvar":{"index":0}}]}],"variances":["covariant"],"requirements":[],"publicBoundary":[]}],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"tailAppendLocal","functions":[],"impls":[]},"operators":[]}
"#

private def mapReturnLocalJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"mapReturnLocal","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:103","tys":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"effs":[[]],"ranges":[]}},"labels":["xs","f"],"positions":[0,1],"args":[{"local":{"index":1}},{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["xs","f"],"params":[{"list":{"elem":{"base":{"name":"Integer"}}}},{"fn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[]}}],"ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"mapReturnLocal","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"mapReturnLocal","functions":[{"name":"fn:103","bodyKey":"%List.map.refined","header":{"tparams":[[false,false],[false,false]],"tparamKinds":["value","value"],"neffs":1,"effParams":[{"noFail":false}],"names":["xs","f"],"params":[{"list":{"elem":{"tvar":{"index":0}}}},{"fn":{"names":["value"],"params":[{"tvar":{"index":0}}],"ret":{"tvar":{"index":1}},"eff":[{"rho":{"index":0}}]}}],"ret":{"refined":{"base":{"list":{"elem":{"tvar":{"index":1}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}},"eff":[{"rho":{"index":0}}],"rangeParams":[],"proofSteps":null},"dictParams":[]}],"impls":[]},"operators":[]}
"#

-- 結果型だけを長さ+1にした対照。束縛の"ty"は変えず、二つの"ret"（surfaceとcoreのheader）だけを置き換える。
private def mapReturnLocalBeyondJson : String :=
  mapReturnLocalJson.replace r#""ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}}}}}}"#
    r#""ret":{"refined":{"base":{"list":{"elem":{"base":{"name":"Integer"}}}},"predicate":{"eq":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":0}}}},"right":{"add":{"left":{"measure":{"operation":"listLength","argument":{"var":{"index":2}}}},"right":{"integer":{"value":1}}}}}}}}"#

-- 同じ二つの入力に、returnの位置[0,0,1,1,0]で前提の0番を使う証明書を載せたもの。
private def mapReturnLocalCertJson : String :=
  mapReturnLocalJson.replace r#""logicCertificates":[]"#
    r#""logicCertificates":[{"path":[0,0,1,1,0],"index":0,"certificate":{"use":{"index":0}},"actions":[]}]"#

private def mapReturnLocalBeyondCertJson : String :=
  mapReturnLocalBeyondJson.replace r#""logicCertificates":[]"#
    r#""logicCertificates":[{"path":[0,0,1,1,0],"index":0,"certificate":{"use":{"index":0}},"actions":[]}]"#

private def clampBadCertificateJson : String :=
  clampRefinedJson.replace r#""terms":[["# r#""terms":[[99,1],["#

-- 非末尾のreturnEの型をUnitにしても、返す値の契約は検査する。
private def clampBadReturnJson : String :=
  clampRefinedJson.replace r#""inner":{"local":{"index":1}}"# r#""inner":{"local":{"index":0}}"#

private def decoded (text : String) : Except String (Input × BuiltinInput × StdlibInput × List OperatorEntry) := do
  let j ← Json.parse text
  return (← j.getObjValAs? Input "input", ← j.getObjValAs? BuiltinInput "builtins",
    ← j.getObjValAs? StdlibInput "stdlib", ← j.getObjValAs? (List OperatorEntry) "operators")

private def prepared (text : String) : Except String Prepared := do
  let (i,b,s,ops) ← decoded text
  prepare i b s ops

private def ready (p : Prepared) : Bool :=
  p.outside.isEmpty && p.constructors && p.records && p.implNames && p.unknownBuiltins.isEmpty

private def accepted (text : String) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk

private def rejected (text : String) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error (.typing e) => e.kind == .rejected
    | _ => false

-- decodeTy / Header / Expr.call: 別名展開の型をheader・let・型引数の三位置で照合する。
#guard (match decoded summaryJson with
  | .error _ => false
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ =>
        let expected : Ty := .refined (.list (.base "Integer"))
          (.lt (.integer 0) (.measure .listLength (.var 0)))
        s.header.params == [expected] && match s.body with
          | .bind _ ty (.call (.funName _ [arg] _ _) _ _ _) _ => ty == expected && arg == expected
          | _ => false
      | _ => false
    | _ => false) && accepted summaryJson
-- E_CallDirectValues / B_Bind: 元の局所を参照する結果をletの型に残す。
#guard (match decoded localJson with
  | .error _ => false
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ ty _ _ => ty == .refined (.base "Integer") (.eq (.var 0) (.var 1))
        | _ => false
      | _ => false
    | _ => false) && accepted localJson
-- closeCallResult / outerType: 非値の呼び出しと文脈を出る束縛の結果はIntegerで書き出す。
#guard (match decoded nonvalueJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ ty _ _ => ty == .base "Integer"
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted nonvalueJson
#guard (match decoded escapingJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ ty (.block (.bind _ inner _ _)) _ => ty == .base "Integer" &&
            inner == .refined (.base "Integer") (.eq (.var 0) (.var 1))
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted escapingJson
-- 処理系は束縛の右辺の呼び出しの値でない引数を隠れた束縛へ出し、交換には普通の束縛として
-- 書き出す（設計書 02-05「Hoisting non-value arguments」）。nonvalueJson と同じ本文は
-- `bind $1 <- block x end block` と `bind y <- same(n: $1)` になり、出した局所は値なので
-- localJson と同じ一層が残る。規則と検査器は変えない。
private def nonvalueHoistedJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"nonvalueResult","excluded":[],"definitions":[{"name":"probe (fn:0)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"bind":{"shadow":false,"ty":{"base":{"name":"Integer"}},"expr":{"block":{"body":{"last":{"expr":{"local":{"index":0}}}}}},"rest":{"bind":{"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"expr":{"call":{"callee":{"funName":{"name":"fn:1","tys":[],"effs":[],"ranges":[]}},"labels":["n"],"positions":[0],"args":[{"local":{"index":0}}]}},"rest":{"last":{"expr":{"local":{"index":0}}}}}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["x"],"params":[{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}},{"name":"same (fn:1)","annotations":{},"scope":{"inScope":{"surface":{"package":"root","coverageView":[],"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"last":{"expr":{"local":{"index":0}}}},"dictParams":[],"implementation":null,"method":null,"supers":[]},"core":{"header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["n"],"params":[{"base":{"name":"Integer"}}],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"eff":[],"rangeParams":[],"proofSteps":null},"body":{"ret":{"value":{"const":{"value":"unit"}}}},"lambdaEffects":[],"supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"nonvalueResult","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"nonvalueResult","functions":[],"impls":[]},"operators":[]}
"#
#guard (match decoded nonvalueHoistedJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ hidden (.block _) (.bind _ ty (.call _ _ _ (.cons (.local 0) .nil)) _) =>
            hidden == .base "Integer" && ty == .refined (.base "Integer") (.eq (.var 0) (.var 1))
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted nonvalueHoistedJson
-- 隠れた束縛へ出した形の三つの独立入力（処理系の desugar_export の HOISTED_EXAMPLES の書き出し）。
-- 呼出しの結果型が値でない引数を読むとき、処理系は引数を文の位置へ出して普通の束縛として書き出す
-- （設計書 02-05「Hoisting non-value arguments」）。出した局所は値なので、既存の B_Bind・
-- E_CallDirectValues が結果の層を残し、規則を変えずに受理する。結果型は篩を持たせず、
-- 証明書の要る論理の照会を作らない形にした（出さずに手で書いた `bind y <- seed + 1` も、
-- 加算の関係の照会に証明書が要るので、証明書の無い入力では断る）。
-- hoistedBindJson: `bind m <- same(n: same(n: seed))` を `bind $1 <- same(n: seed)`、
-- `bind m <- same(n: $1)` として書き出す（P2-b の形）。
private def hoistedBindJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"hoistedBind","excluded":[],"definitions":[{"annotations":{},"name":"probe (fn:0)","scope":{"inScope":{"core":{"body":{"letIn":{"body":{"letIn":{"body":{"ret":{"value":{"var":{"index":0}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}}}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}}}}}},"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"base":{"name":"Unit"}}}}}},"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}},"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}},{"annotations":{},"name":"same (fn:1)","scope":{"inScope":{"core":{"body":{"ret":{"value":{"var":{"index":0}}}},"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"base":{"name":"Unit"}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"hoistedBind","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"hoistedBind","functions":[],"impls":[]},"operators":[]}
"#
-- hoistedContraJson: 結果の関数型の引数（負の位置）が n を読む `contra(n: same(n: seed))` を、
-- `bind $1 <- same(n: seed)`、`bind f <- contra(n: $1)` として書き出す（P3 の形）。
private def hoistedContraJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"hoistedContra","excluded":[],"definitions":[{"annotations":{},"name":"probe (fn:0)","scope":{"inScope":{"core":{"body":{"letIn":{"body":{"letIn":{"body":{"ret":{"value":{"const":{"value":{"integer":{"value":0}}}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}}}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:2","ranges":[],"tys":[]}}}}}},"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:2","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"last":{"expr":{"returnE":{"inner":{"literal":{"value":{"integer":{"value":0}}}},"ret":{"base":{"name":"Unit"}}}}}},"shadow":false,"ty":{"fn":{"eff":[],"names":["x"],"params":[{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}],"ret":{"base":{"name":"Integer"}}}}}},"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}},{"annotations":{},"name":"contra (fn:1)","scope":{"inScope":{"core":{"body":{"ret":{"value":{"lam":{"body":{"ret":{"value":{"var":{"index":0}}}},"names":["x"],"params":[{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}]}}}},"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"fn":{"eff":[],"names":["x"],"params":[{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}],"ret":{"base":{"name":"Integer"}}}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[[]],"supers":[]},"surface":{"body":{"last":{"expr":{"returnE":{"inner":{"lam":{"body":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"base":{"name":"Unit"}}}}}},"eff":[],"names":["x"],"params":[{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}],"ret":{"base":{"name":"Integer"}}}},"ret":{"base":{"name":"Unit"}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"fn":{"eff":[],"names":["x"],"params":[{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}],"ret":{"base":{"name":"Integer"}}}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}},{"annotations":{},"name":"same (fn:2)","scope":{"inScope":{"core":{"body":{"ret":{"value":{"var":{"index":0}}}},"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"base":{"name":"Unit"}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"hoistedContra","prims":[],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"hoistedContra","functions":[],"impls":[]},"operators":[]}
"#
-- hoistedReturnOpJson: `return same(n: same(n: seed)) + 1` を、`bind $2 <- same(n: seed)`、
-- `bind $1 <- same(n: $2)`、`return $1 + 1` として書き出す（r10 の形）。
private def hoistedReturnOpJson : String := r#"
{"input":{"dataTypes":[],"group":"refinement_domains","name":"hoistedReturnOp","excluded":[],"definitions":[{"annotations":{},"name":"probe (fn:0)","scope":{"inScope":{"core":{"body":{"letIn":{"body":{"letIn":{"body":{"letIn":{"body":{"letIn":{"body":{"app":{"args":[{"var":{"index":1}},{"var":{"index":0}}],"callee":{"prim":{"effs":[],"name":"%Integer.add","ranges":[],"tys":[]}}}},"bound":{"ret":{"value":{"const":{"value":{"integer":{"value":1}}}}}}}},"bound":{"ret":{"value":{"var":{"index":0}}}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}}}}}},"bound":{"app":{"args":[{"var":{"index":0}}],"callee":{"fnRef":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}}}}}},"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"bind":{"expr":{"call":{"args":[{"local":{"index":0}}],"callee":{"funName":{"effs":[],"name":"fn:1","ranges":[],"tys":[]}},"labels":["n"],"positions":[0]}},"rest":{"last":{"expr":{"returnE":{"inner":{"binary":{"lhs":{"local":{"index":0}},"op":"add","operand":{"base":{"name":"Integer"}},"rhs":{"literal":{"value":{"integer":{"value":1}}}}}},"ret":{"base":{"name":"Unit"}}}}}},"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}},"shadow":false,"ty":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["seed"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"base":{"name":"Integer"}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}},{"annotations":{},"name":"same (fn:1)","scope":{"inScope":{"core":{"body":{"ret":{"value":{"var":{"index":0}}}},"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"lambdaEffects":[],"supers":[]},"surface":{"body":{"last":{"expr":{"returnE":{"inner":{"local":{"index":0}},"ret":{"base":{"name":"Unit"}}}}}},"coverageView":[],"dictParams":[],"header":{"eff":[],"effParams":[],"names":["n"],"neffs":0,"params":[{"base":{"name":"Integer"}}],"proofSteps":null,"rangeParams":[],"ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":{"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},"tparamKinds":[],"tparams":[]},"implementation":null,"method":null,"package":"root","supers":[]}}}}],"constants":[],"ops":[],"effects":[],"primOps":[],"classes":[],"impls":[],"scopeAcceptance":null,"patternConstants":[],"candidates":[],"aliases":[],"records":[],"testers":[],"externals":[],"issuerEffects":[],"handlerObservations":[],"logicCertificates":[]},"builtins":{"group":"refinement_domains","name":"hoistedReturnOp","prims":[{"classConstraints":[],"eff":[],"effParams":[],"kind":"pure","name":"%Integer.add","names":["left","right"],"neffs":0,"opEff":null,"params":[{"base":{"name":"Integer"}},{"base":{"name":"Integer"}}],"ret":{"base":{"name":"Integer"}},"rkinds":[],"shape":"untargeted","tparamKinds":[],"tparams":[],"unconvertibleTypes":[]}],"effects":[],"resources":[],"dataDecls":[],"summaries":[],"statePure":[],"supplementalData":[],"supplementalPrims":[],"effKinds":[],"valKinds":[],"admitsR":[],"valContents":[],"opaqueNames":[]},"stdlib":{"group":"refinement_domains","name":"hoistedReturnOp","functions":[],"impls":[]},"operators":[{"name":"%Integer.add","op":"add","operand":{"base":{"name":"Integer"}}}]}
"#
private def selfLayer : Ty := .refined (.base "Integer") (.eq (.var 0) (.var 1))
-- 出した束縛の右辺は値の引数の直接の呼出しになり、二つの束縛の型は直前の局所を読む層を残す。
#guard (match decoded hoistedBindJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ hidden (.call _ _ _ (.cons (.local 0) .nil))
            (.bind _ ty (.call _ _ _ (.cons (.local 0) .nil)) _) => hidden == selfLayer && ty == selfLayer
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted hoistedBindJson
#guard (match decoded hoistedContraJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ hidden (.call _ _ _ (.cons (.local 0) .nil))
            (.bind _ _ (.call _ _ _ (.cons (.local 0) .nil)) _) => hidden == selfLayer
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted hoistedContraJson
#guard (match decoded hoistedReturnOpJson with
  | .ok (i,_,_,_) => match i.definitions with
    | d :: _ => match d.scope with
      | .inScope s _ => match s.body with
        | .bind _ inner (.call _ _ _ (.cons (.local 0) .nil))
            (.bind _ outer (.call _ _ _ (.cons (.local 0) .nil)) (.last (.returnE _ (.binary _ _ (.local 0) _)))) =>
            inner == selfLayer && outer == selfLayer
        | _ => false
      | _ => false
    | _ => false
  | .error _ => false) && accepted hoistedReturnOpJson
-- checkProgramAccepted: 準備の成功後に、契約を越す四つの主張をtyping.rejectedとして断る。
#guard rejected summaryBeyondJson
#guard rejected localBeyondJson
#guard rejected nonvalueBeyondJson
#guard rejected escapingBeyondJson
-- inferBlockExpectedCandidates: 全体のordinary候補でも直接呼び出しの束縛を保つ。
#guard accepted fallbackJson
-- makeOpPrim / StandardOperatorPrecision: 精密名は比較の事実を実入口へ渡す。比較の事実は比較そのもの
-- （同値の篩を極性で簡約して開く）なので、式の形も文の形も、証明書なしで推論の自前の探索が示す。
-- 文の形に交換の証明書（`low <= x and x <= high` の義務を二つの一次の事実の和で閉じる反証）を渡しても受理し、
-- その証明書を壊すと断る。
#guard accepted clampExpressionJson
#guard accepted clampRefinedJson
#guard accepted clampStatementsNoCertificatesJson
#guard rejected clampBadCertificateJson
#guard rejected clampBadReturnJson
#guard rejected clampOrdinaryJson

-- makeOpPrimは精密名を受け、CanonicalNamesは表にないその名前を保つ。
#guard CanonicalNames.primitiveName "%Integer.lessOrEqual.refined" == "%Integer.lessOrEqual.refined"
#guard match decoded clampRefinedJson with
  | .error _ => false
  | .ok (_,_,_,ops) => ((makeOpPrim [] ops) (.binary .le) (.base .integer)).map Prod.fst ==
      some "%Integer.lessOrEqual.refined"

private def operatorType (text : String) (expected : Benitoite.Release.Refinement.Ty) : Bool :=
  match prepared text with
  | .error _ => false
  | .ok p => ready p && match Check.checkExpr p.input [] [some (.base .integer)] [] none .other []
      (.binary .le (.base .integer) (.literal (.integer ⟨0,by decide⟩)) (.local 0)) with
    | .error _ => false
    | .ok (a,_) => CheckCompare.rawTyEq [] a expected

-- CheckInfer.binary: 通常名はBoolean、精密名は元の局所に戻した比較の篩を持つ。
#guard operatorType clampOrdinaryJson (.base .boolean)
#guard operatorType clampRefinedJson (.refined (.base .boolean)
  (Benitoite.Release.Refinement.predicateIff
    (Benitoite.Release.Refinement.boolCond (.var 0) true) (.le (.integer 0) (.var 1))))

-- preferClosing: 後戻り前の案内が実検査に通らず、ordinaryの案内は通ることを別に調べる。
private def fallbackCandidate (mode : CheckValueBinding.BindingMode) (close : Bool) : Bool :=
  match prepared fallbackJson with
  | .error _ => false
  | .ok p => match p.materials.program.defs "fn:0" with
    | none => false
    | some d =>
      let q := CheckDeclarations.definitionInput p.input d
      let Γ : Benitoite.Release.Refinement.Ctx := [some (.base .integer)]
      match CheckInfer.inferBlockFuel 128 q
          {logic := q.logicCertificates, bindingMode := mode, closeValues := close}
          [] [] [] Γ [] (some d.ret) .tail [] d.body with
      | .error _ => false
      | .ok s => Check.checkBlockAt q [] [] [] Γ [] (some d.ret) .tail [] d.body
          (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
          (CheckFinite.guide q.formation.atoms s.guide)

#guard !fallbackCandidate .related true
#guard fallbackCandidate .ordinary true

-- 取りまとめの指示により、行18は今の閉じ方に従う拒否を期待する。
-- checkProgramAccepted: 復号・準備・表検査の失敗やunknownではなくtyping.rejectedである。
#guard rejected lengthMapJson
-- 局所を挟む形の拒否は層の除去ではなく、証明書の欠けである。束縛の二つの篩は署名の篩と同じで問い合わせを
-- 作らず、残る唯一の問い合わせはreturnの[0,0,1,1,1,0]の推移 n=L(m) ∧ L(m)=L(xs) ⇒ n=L(xs) である。
-- 自動の候補（CheckPropositional.automatic）は線形の結合を探さないので、logicCertificatesが空だと断る。
#guard rejected lengthMapLocalJson
-- 同じ入力に、その問い合わせを係数1の線形結合で閉じる反証を載せると、実入口が受理する。
#guard accepted lengthMapLocalCertJson

-- 注釈の無いbind ys <- List.map(xs: xs, f: f)の後にreturn ysとする形。
-- letの型はList.mapの署名の篩を引数で置き換えたものと同じで、returnの位置[0,0,1,1,0]は
-- 結果型と構文的に一致するので問い合わせを作らない。証明書なしで受理し、載せても受理する。
#guard accepted mapReturnLocalJson
#guard accepted mapReturnLocalCertJson
-- 長さ+1の主張は、returnの問い合わせ L(ys)=L(xs) ⇒ L(ys)=L(xs)+1 が閉じず、型付けで断る。
-- 前提をそのまま使う証明書を載せても、ゴールと一致しないので断る。
#guard rejected mapReturnLocalBeyondJson
#guard rejected mapReturnLocalBeyondCertJson
-- inferExpr / closeCallResult: 書き出したletの型は、値の引数の呼び出しを推論した型と一致する。
#guard match prepared mapReturnLocalJson with
  | .error _ => false
  | .ok p => ready p && match p.materials.program.defs "fn:0" with
    | none => false
    | some d => match d.body with
      | .bind _ ty e _ =>
        let Γ : Benitoite.Release.Refinement.Ctx := d.params.reverse.map some
        match Check.checkExpr p.input [] Γ [] none .other [] e with
        | .error _ => false
        | .ok (a,_) => CheckCompare.rawTyEq [] ty a
      | _ => false

-- inferExpr / closeCallResult: 書き出したletのIntegerは実際の優先の候補の型と一致する。
#guard match prepared lengthMapJson with
  | .error _ => false
  | .ok p => ready p && match p.materials.program.defs "fn:0" with
    | none => false
    | some d => match d.body with
      | .bind _ ty e _ =>
        let Γ := d.params.reverse.map some
        match Check.checkExpr p.input [] Γ [] none .other [] e with
        | .error _ => false
        | .ok (a,_) => CheckCompare.rawTyEq [] a (.base .integer) && CheckCompare.rawTyEq [] ty a
      | _ => false

-- StandardHeadTail.appendSignature / tailSignature: 非値を閉じた後の事実を要求すると拒否する。
#guard rejected appendNonvalueJson
#guard accepted appendBaseJson
#guard accepted appendValueJson
#guard rejected tailAppendJson
#guard accepted tailAppendBaseJson
-- 局所aを挟むtailは、aの篩とtailの結果の篩を保つ。Someの腕の唯一の問い合わせ
-- [0,0,1,1,1,0,1,1,0,0]は、Someの場合分けと線形の結合を要するので、証明書が無いと断り、載せると受理する。
#guard rejected tailAppendLocalJson
#guard accepted tailAppendLocalCertJson

-- closeCallResult: 局所を挟む二つのletの型は、注釈の無い束縛で書き出す型（値の引数の呼び出しを推論した型）と一致する。
#guard match prepared tailAppendLocalJson with
  | .error _ => false
  | .ok p => ready p && match p.materials.program.defs "fn:0" with
    | none => false
    | some d => match d.body with
      | .bind _ t1 e1 (.bind _ t2 e2 _) =>
        let Γ : Benitoite.Release.Refinement.Ctx := d.params.reverse.map some
        match Check.checkExpr p.input [] Γ [] none .other [] e1,
            Check.checkExpr p.input [] (Γ.extend t1) [] none .other [] e2 with
        | .ok (a1,_), .ok (a2,_) => CheckCompare.rawTyEq [] t1 a1 && CheckCompare.rawTyEq [] t2 a2
        | _, _ => false
      | _ => false

-- 交換を読む入口と脱糖へ、書き手とは独立に定めた入力と期待コアを渡す。
private def entryInput (name : String) (definitions : List Definition) : Input := {
  group := "refinement_domains", name, definitions, dataTypes := [], excluded := [],
  constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
  issuerEffects := [], handlerObservations := [],
  scopeAcceptance := toJson ({patterns := [], hosts := [], limits := ⟨⟨100,100⟩,⟨100,100⟩⟩} :
    ScopeAcceptanceEntry) }

private def entryHeader (names : List String) (params : List Ty) (ret : Ty) (eff : Eff := []) : Header :=
  { tparams := [], neffs := 0, effParams := [], names, params, ret, eff }

private def entryDef (name : String) (header : Header) (body : Block) (core : Comp)
    (lambdaEffects : List Eff := []) : Definition := {
  name
  scope := .inScope
    { package := "root", coverageView := [], header, body, dictParams := [],
      implementation := none, method := none, supers := [] }
    { header, body := core, lambdaEffects, supers := [] } }

private def readEntry (i : Input) : Except String Input := do
  let (_, inputs) ← readCorpusMaterial (Json.arr #[]) (toJson [i])
  let [input] := inputs | throw "expected one corpus input"
  return input

private def prepareEntry (i : Input) (dataDecls : List DataEntry := []) : Except String (Input × Prepared) := do
  let j ← readEntry i
  let (_, b, s, ops) ← decoded localJson
  let p ← prepare j {b with name := i.name, dataDecls := b.dataDecls ++ dataDecls} {s with name := i.name} ops
  if !ready p then throw "entry was not fully prepared"
  return (j, p)

private def entryResult (i : Input) (dataDecls : List DataEntry := []) : Except String (Except CheckAccept.EntryError Unit) := do
  let (_, p) ← prepareEntry i dataDecls
  return CheckAccept.checkProgramAccepted p.input p.accept p.materials.program

private def entryDesugaring (i : Input) : Except String (List Bool) := do
  let j ← readEntry i
  let p ← j.operationProgram
  let constants ← j.constantTables
  let atoms := (collectAtoms (toJson j)).eraseDups
  j.definitions.mapM fun d => do
    let .inScope surface core := d.scope | throw "expected a surface definition"
    return canonicalJson (toJson (← desugar atoms [] p surface constants j.constants)) ==
      canonicalJson (toJson core)

private def integerTy : Ty := .base "Integer"
private def equalTo (i : Nat) : Ty := .refined integerTy (.eq (.var 0) (.var i))
private def integerTypeArgument : Ty := .refined integerTy (.le (.integer 0) (.var 0))

private def dependentSignatureJson : String := r#"
{"dependentFn":{"names":["value"],"params":[{"base":{"name":"Integer"}}],
 "ret":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":
   {"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}},
 "eff":[{"kind":"fail","error":{"refined":{"base":{"base":{"name":"Integer"}},"predicate":
   {"eq":{"left":{"var":{"index":0}},"right":{"var":{"index":1}}}}}}}]}}
"#

private def partialInput (signature typeArg : Ty) (partialRet : Ty) (partialEff : Eff) : Input :=
  let choose := {entryHeader ["value", "prefix", "saved"] [integerTy, integerTy, integerTy]
      (equalTo 3) [.fail (equalTo 3)] with tparams := [(false, false)], tparamKinds := [.value]}
  let probe := entryHeader ["outer"] [integerTy] signature
  entryInput "partial" [
    entryDef "probe (fn:0)" probe (.last (.partialCall (.funName "fn:1" [typeArg] [])
        ["value", "prefix", "saved"] [.expr (some "saved") 2 (.local 0),
          .hole (some "value") 0 integerTy, .expr (some "prefix") 1 (.literal (.integer 7))]
        partialRet partialEff))
      (.ret (.dependentLam signature (.letIn (.ret (.var 1)) (.letIn (.ret (.const (.integer 7)))
        (.app (.fnRef "fn:1" [integerTypeArgument] []) [.var 2, .var 0, .var 1])))))
      [[.fail (equalTo 1)]],
    entryDef "choose (fn:1)" choose (.last (.local 2)) (.ret (.var 2))]

private def acceptedEntry (i : Input) (dataDecls : List DataEntry := []) : Bool :=
  match entryResult i dataDecls with
  | .ok (.ok ()) => true
  | _ => false

private def rejectedEntry (i : Input) (path : List Nat) (reason : String) (dataDecls : List DataEntry := []) : Bool :=
  match entryResult i dataDecls with
  | .ok (.error (.typing e)) => e.kind == .rejected && e.path == path && e.reason == reason
  | _ => false

private def dependentEntries : Except String (List Bool) := do
  let signature : Ty ← Json.parse dependentSignatureJson >>= fromJson?
  let i := partialInput signature integerTypeArgument (equalTo 1) [.fail (equalTo 1)]
  let wrongArg := partialInput signature (.tvar 0) (equalTo 1) [.fail (equalTo 1)]
  let captured := partialInput signature integerTypeArgument (equalTo 2) [.fail (equalTo 1)]
  let pure := partialInput signature integerTypeArgument (equalTo 1) []
  let core ← entryDesugaring i
  let wrongArgCore ← entryDesugaring wrongArg
  let capturedCore ← entryDesugaring captured
  let pureCore ← entryDesugaring pure
  return [acceptedEntry i, core == [true, true], wrongArgCore == [false, true],
    capturedCore == [false, true], pureCore == [false, true],
    rejectedEntry wrongArg [0,0,1,0] "call signature is invalid",
    rejectedEntry captured [0,0,1] "type or certificate check failed",
    rejectedEntry pure [0,0,1] "type or certificate check failed"]

#guard dependentEntries.toOption == some [true, true, true, true, true, true, true, true]

private def twoHolesInput (name : String) (params : List Ty)
    (first second : Ty) (signature : Ty) (core : Val) (outer : Bool := false) : Input :=
  let target := entryHeader ["n", "x"] params integerTy
  let probe := entryHeader (if outer then ["outer"] else []) (if outer then [integerTy] else []) signature
  let body := Expr.partialCall (.funName "fn:0" [] []) ["n", "x"]
    [.hole (some "n") 0 first, .hole (some "x") 1 second] integerTy []
  entryInput name [
    entryDef "target (fn:0)" target (.last (.local 0)) (.ret (.var 0)),
    entryDef "probe (fn:1)" probe (.last body) (.ret core) [[]]]

private def callTwoSlots : Comp := .app (.fnRef "fn:0" [] []) [.var 1, .var 0]

private def twoHoles : Input :=
  let params := [integerTy, equalTo 1]
  let sig := Ty.dependentFn ["n", "x"] params integerTy []
  twoHolesInput "two-holes" params integerTy (equalTo 1) sig (.dependentLam sig callTwoSlots)

private def outerHole : Input :=
  let params := [integerTy, equalTo 1]
  let sig := Ty.fn ["n", "x"] params integerTy []
  twoHolesInput "outer-hole" [integerTy, integerTy] integerTy (equalTo 2) sig
    (.lam ["n", "x"] params callTwoSlots) true

private def forwardHoles : Input :=
  let sig := Ty.dependentFn ["n", "x"] [integerTy, equalTo 1] integerTy []
  twoHolesInput "forward-holes" [integerTy, equalTo 1] (equalTo 1) (equalTo 1)
    sig (.dependentLam sig callTwoSlots)

private def explicitLambda (name : String) (rangeParams : List Benitoite.Scope.Domain.Kind := []) : Input :=
  let ret := equalTo 1
  let sig := Ty.dependentFn ["n"] [integerTy] ret []
  entryInput name [
    entryDef "probe (fn:0)" {entryHeader [] [] sig with rangeParams}
      (.last (.lam ["n"] [integerTy] ret [] (.last (.returnE ret (.local 0)))))
      (.ret (.dependentLam sig (.ret (.var 0)))) [[]]]

private def outerLambda : Input :=
  let sig := Ty.fn ["n", "x"] [integerTy, equalTo 1] (equalTo 1) []
  entryInput "outer-lambda" [
    entryDef "probe (fn:0)" (entryHeader ["outer"] [integerTy] sig)
      (.last (.lam ["n", "x"] [integerTy, equalTo 2] (equalTo 3) [] (.last (.local 2))))
      (.ret (.lam ["n", "x"] [integerTy, equalTo 1] (.ret (.var 2)))) [[]]]

private def effectLambda : Input :=
  let eff := [.fail (equalTo 1)]
  let sig := Ty.dependentFn ["n"] [integerTy] integerTy eff
  entryInput "effect-lambda" [
    entryDef "probe (fn:0)" (entryHeader [] [] sig)
      (.last (.lam ["n"] [integerTy] integerTy eff (.last (.local 0))))
      (.ret (.dependentLam sig (.ret (.var 0)))) [eff]]

-- 間接呼び出しでは二つの実引数を束縛する。事実 2 は x = 7、事実 5 は n = 7。
private def sameArgumentCertificate : LogicCertificateEntry :=
  { path := [0,2,1,0,22,2,1], index := 0, actions := []
    certificate := .substitute (.eq (.var 1) (.var 0)) (.integer 7) (.var 1)
      (.symm (.hyp 5)) (.use 2) .integer }

private def callTwoHoles (x : Int) (certified : Bool := true) : Input :=
  let definitions := twoHoles.definitions ++ [
    entryDef "call (fn:2)" (entryHeader [] [] integerTy)
      (.last (.call (.call (.funName "fn:1" [] []) [] [] []) [some "n", some "x"] [0, 1]
        [.literal (.integer 7), .literal (.integer x)]))
      (.letIn (.app (.fnRef "fn:1" [] []) [])
        (.letIn (.ret (.const (.integer 7))) (.letIn (.ret (.const (.integer x)))
          (.app (.var 2) [.var 1, .var 0]))))]
  {twoHoles with definitions, logicCertificates := if certified then [sameArgumentCertificate] else []}

private def contravariantHole : Input :=
  let cb n := Ty.fn ["value"] [equalTo n] integerTy []
  let sig := Ty.dependentFn ["n", "callback"] [integerTy, cb 1] integerTy []
  let broad := Expr.lam ["value"] [integerTy] integerTy [] (.last (.local 0))
  entryInput "contravariant-hole" [
    entryDef "target (fn:0)" (entryHeader ["n", "callback"] [integerTy, cb 1] integerTy)
      (.last (.local 1)) (.ret (.var 1)),
    entryDef "probe (fn:1)" (entryHeader [] [] sig)
      (.last (.partialCall (.funName "fn:0" [] []) ["n", "callback"]
        [.hole (some "n") 0 integerTy, .hole (some "callback") 1 (cb 1)] integerTy []))
      (.ret (.dependentLam sig callTwoSlots)) [[]],
    entryDef "call (fn:2)" (entryHeader [] [] integerTy)
      (.last (.call (.funName "fn:0" [] []) [some "n", some "callback"] [0, 1]
        [.literal (.integer 7), broad]))
      (.letIn (.ret (.lam ["value"] [integerTy] (.ret (.var 0))))
        (.app (.fnRef "fn:0" [] []) [.const (.integer 7), .var 0])) [[]]]

#guard acceptedEntry twoHoles && (entryDesugaring twoHoles).toOption == some [true, true]
#guard acceptedEntry (explicitLambda "explicit-lambda") &&
  (entryDesugaring (explicitLambda "explicit-lambda")).toOption == some [true]
#guard acceptedEntry (explicitLambda "open-explicit-lambda" [.host]) &&
  (entryDesugaring (explicitLambda "open-explicit-lambda" [.host])).toOption == some [true]
#guard acceptedEntry outerHole && (entryDesugaring outerHole).toOption == some [true, true]
#guard acceptedEntry outerLambda && (entryDesugaring outerLambda).toOption == some [true]
#guard acceptedEntry effectLambda && (entryDesugaring effectLambda).toOption == some [true]
#guard acceptedEntry (callTwoHoles 7)
#guard rejectedEntry (callTwoHoles 7 false) [0,2,1] "type or certificate check failed"
#guard rejectedEntry (callTwoHoles 8) [0,2,1] "type or certificate check failed"
#guard rejectedEntry forwardHoles [0,1,1] "type or certificate check failed"
#guard acceptedEntry contravariantHole && (entryDesugaring contravariantHole).toOption == some [true, true, true]

private def sevenTy : Ty := .refined integerTy (.eq (.var 0) (.integer 7))

private def tripleData : DataEntry :=
  { builtin := .ordinary, package := "root", typeName := "Triple", name := "data:0"
    isRecord := false, extensible := false, ntys := 0
    ctors := [{ name := "con:0:0", constructorName := some "Triple", fields := none
                args := [integerTy, integerTy, sevenTy] }] }

private def partialTriple (first second : Nat) (fixed : Expr)
    (rangeParams : List Benitoite.Scope.Domain.Kind) : Input :=
  let ret := Ty.data "data:0" []
  let names := ["arg1", "arg2"]
  let header := { entryHeader ["outer", "seven"] [integerTy, sevenTy]
    (.fn names [equalTo 2, equalTo 2] ret []) with rangeParams }
  let body := Expr.partialCon "con:0:0" []
    [.hole none 0 (equalTo first), .hole none 1 (equalTo second), .expr none 2 fixed]
  let core := Comp.ret (.lam names [equalTo 2, equalTo 2]
    (.letIn (.ret (.var 2)) (.ret (.con "con:0:0" [] [.var 2, .var 1, .var 0]))))
  { entryInput "partial-triple" [entryDef "probe (fn:0)" header (.last body) core [[]]] with
    dataTypes := [tripleData.info] }

-- 各穴の型は outer を指す。二番目では先行する穴の分だけ番号が増える。
#guard ([[], [.host]] : List (List Benitoite.Scope.Domain.Kind)).all fun ranges =>
  let i := partialTriple 2 3 (.local 0) ranges
  acceptedEntry i [tripleData] && (entryDesugaring i).toOption == some [true]

-- 7 を要求する三番目の引数に 8 を渡す。穴の型と構成子の表は正例と同じである。
#guard ([[], [.host]] : List (List Benitoite.Scope.Domain.Kind)).all fun ranges =>
  rejectedEntry (partialTriple 2 3 (.literal (.integer 8)) ranges) [0,0,1]
    "type or certificate check failed" [tripleData]

-- 一番目の穴の型に 3 を書くと、その位置に束縛が無い。
#guard ([[], [.host]] : List (List Benitoite.Scope.Domain.Kind)).all fun ranges =>
  rejectedEntry (partialTriple 3 3 (.local 0) ranges) [0,0,1]
    "type or certificate check failed" [tripleData]

-- 二番目の穴の型の番号 1 は一番目の穴を指す。独立脱糖への変換で拒否する。
#guard match entryDesugaring (partialTriple 2 1 (.local 0) []) with
  | .error reason => reason == "partial constructor hole depends on an earlier hole"
  | .ok _ => false

-- Person.nickname の宣言、構成子順、欄の位置から手で定めた結果型を照合する。
open Benitoite.Release.Refinement (Term Pred) in
private def nicknameAccessor : Except String Bool := do
  let optionString := Ty.data "data:235" [.base "String"]
  let decl : RecordConDecl := {
    data := "data:43", ntys := 0
    fields := ["displayName", "address", "nickname", "scores", "active", "count"]
    args := [.base "String", .data "data:696" [], optionString,
      .list (.map (.base "String") (.base "Float")), .base "Boolean", integerTy] }
  let field := Term.field ⟨"data:43", "con:43:0", 2, .data⟩ (.var 1)
  let agrees := fun c =>
    let result := Pred.constructorIs (.var 0) c
    let member := Pred.constructorIs field c
    Pred.or (.and result member) (.and (.not result) (.not member))
  let expected := Ty.refined optionString
    (.and (.and (agrees "con:235:0") (.and (agrees "con:235:1") .truth)) (.dataEq (.var 0) field))
  let core : CoreDef := {
    header := entryHeader ["value"] [.data "data:43" []] expected
    body := .matchC (.var 0) [.mk [⟨.con "con:43:0" [.wild, .wild, .var, .wild, .wild, .wild], [0]⟩]
      none (.ret (.var 0))]
    lambdaEffects := [], supers := [] }
  let i := { entryInput "person-nickname-accessor" [
    { name := "Person.nickname (fn:46)", scope := .accessor "fn:46" "con:43:0" 2 decl core }] with
    dataTypes := [
      ⟨.ordinary, "root", "data:43", "Person", true, false, [("con:43:0", "Person")]⟩,
      ⟨.ordinary, "root", "data:696", "Address", true, false, [("con:696:0", "Address")]⟩,
      ⟨.option, "stdlib", "data:235", "Option", false, false,
        [("con:235:0", "Some"), ("con:235:1", "None")]⟩] }
  let j ← readEntry i
  let [definition] := j.definitions | throw "expected one accessor definition"
  let .accessor name con index decl expectedCore := definition.scope | throw "expected an accessor"
  let p ← j.operationProgram
  let lean ← desugarAccessor [] [] p name con index decl
  return canonicalJson (toJson lean.header.ret) == canonicalJson (toJson expectedCore.header.ret)

#guard nicknameAccessor.toOption == some true

private def telescopeInput (names : List String) (second : Ty) : Input :=
  let action := Ty.dependentFn names [integerTy, second] (equalTo 2) [.fail (equalTo 1)]
  let h := entryHeader ["action"] [action] (.base "Unit")
  entryInput "telescope" [entryDef "probe (fn:0)" h (.last .unit) (.ret (.const .unit))]

#guard acceptedEntry (telescopeInput ["limit", "x"] (equalTo 1))
#guard rejectedEntry (telescopeInput ["limit", "x"] (equalTo 2)) [0,0]
  "function declaration or body is invalid"
#guard match prepareEntry (telescopeInput ["x"] (equalTo 1)) with
  | .error reason => reason == "invalid parameter names"
  | .ok _ => false

private def nonemptyListTy : Ty :=
  .refined (.list integerTy) (.lt (.integer 0) (.measure .listLength (.var 0)))

-- v17 の腕はパターン変数を先に、次に外側の変数を読む。型付けとコアではその間に照合値を束縛する。
private def guardInput (guard : Nat) (unreachable : Expr) : Input :=
  let h := entryHeader ["flag", "xs"] [.base "Boolean", nonemptyListTy] integerTy
  let emptyAlt : Alternative := ⟨.list [] none [], []⟩
  let first : Alternative := ⟨.list [.const (.integer 0), .var, .var] (some .skip) [], [0,1]⟩
  let second : Alternative := ⟨.list [.const (.integer 1), .var, .var] (some .skip) [], [1,0]⟩
  let fallback : Alternative := ⟨.list [.var] (some .skip) [], [0]⟩
  let body := Block.last (.matchE integerTy (.local 0) [
    .mk [emptyAlt] none (.last unreachable),
    .mk [first, second] (some (.local guard)) (.last (.local 1)),
    .mk [fallback] none (.last (.local 0))])
  let core := Comp.letIn (.ret (.var 0)) (.matchC (.var 0) [
    .mk [emptyAlt] none (.ret (.const (.integer 8))),
    .mk [first, second] (some (.ret (.var 4))) (.ret (.var 1)),
    .mk [fallback] none (.ret (.var 0))])
  let failing := entryHeader [] [] integerTy [.fail integerTy]
  entryInput "guard" [entryDef "probe (fn:0)" h body core,
    entryDef "failing (fn:1)" failing (.last (.literal (.integer 8))) (.ret (.const (.integer 8)))]

private def guardPositive : Input := guardInput 3 (.literal (.integer 8))

#guard acceptedEntry guardPositive
#guard (entryDesugaring guardPositive).toOption == some [true, true]
#guard rejectedEntry (guardInput 2 (.literal (.integer 8))) [0,0,1] "type or certificate check failed"
#guard rejectedEntry (guardInput 3 (.literal (.boolean true))) [0,0,1] "type or certificate check failed"
#guard rejectedEntry (guardInput 3 (.call (.funName "fn:99" [] []) [] [] []))
  [0,0,1,0,1,0,0] "call signature is invalid"
#guard rejectedEntry (guardInput 3 (.call (.funName "fn:1" [] []) [] [] []))
  [0,0,1] "type or certificate check failed"

private def widthInput (body : Expr) (core : Const) : Input :=
  let h := entryHeader [] [] (.base "Integer8")
  entryInput "width" [entryDef "probe (fn:0)" h (.last body) (.ret (.const core))]

#guard acceptedEntry (widthInput (.negInteger8 128) (.integer8 (-128)))
#guard (entryDesugaring (widthInput (.negInteger8 128) (.integer8 (-128)))).toOption == some [true]
#guard match entryDesugaring (widthInput (.negInteger8 129) (.integer8 (-129))) with
  | .error reason => reason == "integer constant -129 outside [-128, 127]"
  | .ok _ => false
#guard match entryResult (widthInput (.literal (.integer8 128)) (.integer8 128)) with
  | .error reason => reason == "integer constant 128 outside [-128, 127]"
  | .ok _ => false

-- 交換の値域を、符号付き・符号なしの各構成子と直接負号で確かめる。
private def widthRow (lo hi : Int) (lit : Int → Const) : Bool :=
  let accepts := fun n => (Expr.toSurface {} (.literal (lit n))).isOk
  let rejects := fun n => match Expr.toSurface {} (.literal (lit n)) with
    | .error reason => reason == s!"integer constant {n} outside [{lo}, {hi}]"
    | .ok _ => false
  accepts lo && accepts hi && rejects (hi + 1)

#guard widthRow (-128) 127 .integer8 && widthRow (-32768) 32767 .integer16 &&
  widthRow (-2147483648) 2147483647 .integer32 &&
  widthRow 0 255 (fun n => .byte n.toNat) &&
  widthRow 0 65535 .unsignedInteger16 && widthRow 0 4294967295 .unsignedInteger32 &&
  widthRow 0 18446744073709551615 .unsignedInteger64

#guard ([.negInteger16 32768, .negInteger16 32769, .negInteger32 2147483648,
    .negInteger32 2147483649] : List Expr).map (fun e => (e.toSurface {}).isOk) ==
  [true, false, true, false]

end Benitoite.Exchange.UserRefinedEntryExamples
