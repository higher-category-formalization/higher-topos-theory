module

public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter7.YonedaPathComponents
import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability
import HigherToposTheory.Chapter5.LocalObjectLimits
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# The Yoneda lemma on path components, naturally in the object

Let `F` be a presheaf of spaces on an ∞-category `C` and `c` an object of `C`. By the Yoneda lemma
([HTT, Lemma 5.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342), April 2017, printed
p. 324), homotopy classes of maps `j(c) ⟶ F` correspond to path components of `F(c)`.
`Chapter7/YonedaPathComponents` constructs such a bijection for each `c`, naturally in `F`, but by
an existence statement for one object at a time. Here the bijection is `η ↦ η(id_c)`, and it is
natural in `F` and in `c`.

## Main results

- `presheaves.kanRestriction F g : F(c) ⟶ F(d)` for an edge `g : d ⟶ c` of `C`. It is the map of Kan
  complexes given by the value of `F : Cᵒᵖ ⟶ spaces` on the opposite edge of `g`.
- `presheaves.kanValueMap p c : F'(c) ⟶ F(c)` for a map of presheaves `p : F' ⟶ F`. Restrictions
  commute with it on path components (`presheaves.mapπ₀_kanRestriction_kanValueMap`).
- `presheaves.yonedaPoint c`: the component of the identity in `j(c)(c) = Map(c, c)`.
- `presheaves.yonedaClass η`: the image of this component under `η : j(c) ⟶ F`.
- `presheaves.yonedaClassEquiv`: `η ↦ yonedaClass η` is a bijection onto the components of `F(c)`.
- `presheaves.yonedaClass_comp` and `presheaves.yonedaClass_yonedaEdge_comp`: it is natural in `F`
  and in `c`.

## Route

The space `j(c)(d)` is the mapping space of the simplicial category `realizationSingularCategory C`.
The restriction of `j(c)` along `g : d ⟶ c` is precomposition with `g`, and the value of `j(g)` at
`d` is postcomposition with `g`. Both identities hold for edges of `spaces`, before passing to
homotopy classes. So `j(g)` sends `id_d` to the component of `g`, and the restriction of `id_c`
along `g` is the same component. This gives naturality in `c`.

For bijectivity, let `u ∈ π₀ j(c)(c)` be a universal component, which exists by
`nonempty_corepresentableBy_printedYonedaVertex`. All components of `Map(c, c)` come from edges, so
`u` is the component of some `g : c ⟶ c`. Hence `η(u) = (j(g) ≫ η)(id_c)`, which shows that
`η ↦ η(id_c)` is surjective. Also `η(u)` is the restriction of `η(id_c)` along `g`, so `η(id_c)`
determines `η(u)`, and therefore `η`.

Private declarations of the files under `import all` are used for the vertices and edges of the
two-variable Yoneda map and for the values of a presheaf.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "RS" => realizationSingularCategory
local notation "N" => simplicialNerveFunctor
local notation "O" => NativeCoherentOpposite.O

namespace presheaves

variable {C : SSet.{u}}

/-- The value of the presheaf `F` at the opposite of an edge `g : d ⟶ c`, an edge of `spaces`. -/
private def restrictionEdge (F : (presheaves C) _⦋0⦌) {d c : C _⦋0⦌} (g : C.Edge d c) :
    spaces.{u}.Edge ((vertexEquiv C F).app (op ⦋0⦌) (printedYonedaEvaluationVertex c))
      ((vertexEquiv C F).app (op ⦋0⦌) (printedYonedaEvaluationVertex d)) :=
  (uliftEdge (opEdge g)).map (vertexEquiv C F)

/-- **The restriction map `F(c) ⟶ F(d)`** of a presheaf `F` on `C` along an edge `g : d ⟶ c`: the
map of Kan complexes given by the value of `F : Cᵒᵖ ⟶ spaces` on the opposite edge of `g`
(`spacesEdgeOfHom_kanRestriction`). -/
def kanRestriction (F : (presheaves C) _⦋0⦌) {d c : C _⦋0⦌} (g : C.Edge d c) :
    kanValue F c ⟶ kanValue F d :=
  spacesHom (restrictionEdge F g)

private theorem eval_eq (F : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F =
      (vertexEquiv C F).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) :=
  (eval_presheaf F x).trans (spaces.ofKan_vertexEquiv _)

/-- The edge of `spaces` between the values at `x` given by a map of presheaves. -/
private def valueEdge {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F) (x : C _⦋0⦌) :
    spaces.{u}.Edge ((vertexEquiv C F').app (op ⦋0⦌) (printedYonedaEvaluationVertex x))
      ((vertexEquiv C F).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)) :=
  (p.map (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})).ofEq
    (eval_eq F' x) (eval_eq F x)

/-- **The map `F'(x) ⟶ F(x)`** of Kan complexes given by a map `F' ⟶ F` of presheaves
(`spacesEdgeOfHom_kanValueMap`). -/
def kanValueMap {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F) (x : C _⦋0⦌) :
    kanValue F' x ⟶ kanValue F x :=
  spacesHom (valueEdge p x)

private theorem spacesEdgeOfHom_spacesHom_edge {x y : spaces.{u} _⦋0⦌} (e : spaces.{u}.Edge x y) :
    (spacesEdgeOfHom (spacesHom e)).edge = e.edge := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  exact congrArg Edge.edge (spacesEdgeOfHom_spacesHom (X := X) (Y := Y) e)

/-- The edge of `spaces` given by the restriction map along `g` is the value of the functor `F` on
the opposite edge of `g`. -/
theorem spacesEdgeOfHom_kanRestriction (F : (presheaves C) _⦋0⦌) {d c : C _⦋0⦌} (g : C.Edge d c) :
    (spacesEdgeOfHom (kanRestriction F g)).edge =
      (vertexEquiv C F).app (op ⦋1⦌) (ULift.up (opEdge g).edge) :=
  spacesEdgeOfHom_spacesHom_edge _

/-- The edge of `spaces` given by the value of `p` at `x` is the image of `p` under evaluation at
`x`. -/
theorem spacesEdgeOfHom_kanValueMap {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F)
    (x : C _⦋0⦌) : (spacesEdgeOfHom (kanValueMap p x)).edge =
      (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋1⦌) p.edge :=
  spacesEdgeOfHom_spacesHom_edge _

/-- Evaluation `K × Fun(K, X) ⟶ X` at a fixed functor `F` is `F`. -/
private theorem ev_app {K X : SSet.{u}} (F : ((ihom K).obj X) _⦋0⦌) {n : ℕ} (k : K _⦋n⦌) :
    ((ihom.ev K).app X).app (op ⦋n⦌) (k, (SSet.const F : K ⟶ _).app (op ⦋n⦌) k) =
      ((functionSpaceVertexEquiv K X).symm F).app (op ⦋n⦌) k := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj X)) F
  rw [NatTrans.id_app, types_id_apply, uncurry_id_eq_ev] at h
  rw [h]
  rfl


private theorem const_app_eq_σ {K X : SSet.{u}} (x : X _⦋0⦌) (k : K _⦋1⦌) :
    (SSet.const x : K ⟶ X).app (op ⦋1⦌) k = X.σ 0 x := by
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]

/-- A map from a product sends a pair of edges to a commutative square. -/
private theorem homMk_comp_eq_of_map_product {A B X : SSet.{u}} (W : A ⊗ B ⟶ X) {a a' : A _⦋0⦌}
    {b b' : B _⦋0⦌} (k : A.Edge a a') (l : B.Edge b b') {x y y' z : X _⦋0⦌}
    (e₁ : X.Edge x y) (e₂ : X.Edge y z) (e₁' : X.Edge x y') (e₂' : X.Edge y' z)
    (h₁ : W.app (op ⦋1⦌) (k.edge, B.σ 0 b) = e₁.edge)
    (h₂ : W.app (op ⦋1⦌) (A.σ 0 a', l.edge) = e₂.edge)
    (h₁' : W.app (op ⦋1⦌) (A.σ 0 a, l.edge) = e₁'.edge)
    (h₂' : W.app (op ⦋1⦌) (k.edge, B.σ 0 b') = e₂'.edge) :
    homMk e₁ ≫ homMk e₂ = homMk e₁' ≫ homMk e₂' := by
  have face {p : A _⦋2⦌} {q : B _⦋2⦌} (i : Fin 3) {r : A _⦋1⦌} {s : B _⦋1⦌} (hr : A.δ i p = r)
      (hs : B.δ i q = s) : X.δ i (W.app (op ⦋2⦌) (p, q)) = W.app (op ⦋1⦌) (r, s) := by
    subst hr hs
    exact (SSet.δ_naturality_apply W i (p, q)).symm
  have hx : X.δ 1 (W.app (op ⦋1⦌) (k.edge, l.edge)) = x := by
    rw [← e₁.src_eq, ← h₁, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    exact congrArg (W.app (op ⦋0⦌)) (Prod.ext rfl (l.src_eq.trans (Edge.id b).src_eq.symm))
  have hz : X.δ 0 (W.app (op ⦋1⦌) (k.edge, l.edge)) = z := by
    rw [← e₂.tgt_eq, ← h₂, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    exact congrArg (W.app (op ⦋0⦌)) (Prod.ext (k.tgt_eq.trans (Edge.id a').tgt_eq.symm) rfl)
  let d : X.Edge x z := Edge.mk (W.app (op ⦋1⦌) (k.edge, l.edge)) hx hz
  have t := HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e₁) (e₁₂ := e₂) (e₀₂ := d)
    (W.app (op ⦋2⦌) ((Edge.CompStruct.compId k).simplex, (Edge.CompStruct.idComp l).simplex))
    ((face 2 (Edge.CompStruct.compId k).d₂ (Edge.CompStruct.idComp l).d₂).trans h₁)
    ((face 0 (Edge.CompStruct.compId k).d₀ (Edge.CompStruct.idComp l).d₀).trans h₂)
    (face 1 (Edge.CompStruct.compId k).d₁ (Edge.CompStruct.idComp l).d₁))
  have t' := HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e₁') (e₁₂ := e₂')
    (e₀₂ := d)
    (W.app (op ⦋2⦌) ((Edge.CompStruct.idComp k).simplex, (Edge.CompStruct.compId l).simplex))
    ((face 2 (Edge.CompStruct.idComp k).d₂ (Edge.CompStruct.compId l).d₂).trans h₁')
    ((face 0 (Edge.CompStruct.idComp k).d₀ (Edge.CompStruct.compId l).d₀).trans h₂')
    (face 1 (Edge.CompStruct.idComp k).d₁ (Edge.CompStruct.compId l).d₁))
  exact t.trans t'.symm

/-- Restriction is natural in the presheaf. -/
private theorem restrictionEdge_naturality {F' F : (presheaves C) _⦋0⦌}
    (p : (presheaves C).Edge F' F) {d c : C _⦋0⦌} (g : C.Edge d c) :
    homMk (restrictionEdge F' g) ≫ homMk (valueEdge p d) =
      homMk (valueEdge p c) ≫ homMk (restrictionEdge F g) := by
  have hσ {K X : SSet.{u + 1}} (F : ((ihom K).obj X) _⦋0⦌) (k : K _⦋1⦌) :
      ((ihom.ev K).app X).app (op ⦋1⦌) (k, ((ihom K).obj X).σ 0 F) =
        ((functionSpaceVertexEquiv K X).symm F).app (op ⦋1⦌) k := by
    rw [← ev_app, const_app_eq_σ]
  have hσ' (x : C _⦋0⦌) : ((ihom.ev _).app spaces.{u}).app (op ⦋1⦌)
      (((SSet.uliftFunctor.{u + 1, u}).obj C.op).σ 0 (printedYonedaEvaluationVertex x), p.edge) =
        (valueEdge p x).edge := by
    rw [← const_app_eq_σ (K := ((ihom _).obj spaces.{u})) _ p.edge]
    rfl
  exact homMk_comp_eq_of_map_product ((ihom.ev _).app spaces.{u}) (uliftEdge (opEdge g)) p _ _ _ _
    (hσ _ _) (hσ' d) (hσ' c) (hσ _ _)

/-! ### The values of the Yoneda embedding on edges -/

/-- The mapping space from `d` to `c`, which is the value `j(c)(d)`. -/
private abbrev homSpace (d c : C _⦋0⦌) : KanCat.{u} :=
  ⟨printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c,
    realizationSingularCategory_kanComplex C _ _⟩

private theorem opEdgeMap_edge {d c : C _⦋0⦌} (g : C.Edge d c) :
    opEdgeMap (SSet.yonedaEquiv.symm g.edge) = SSet.yonedaEquiv.symm (opEdge g).edge := by
  apply SSet.yonedaEquiv.injective
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

/-- The value of the two-variable Yoneda map at an edge. -/
private theorem printedYonedaMap_edge {a : (Δ[1] : SSet.{u}) ⟶ C.op} {b : (Δ[1] : SSet.{u}) ⟶ C} :
    (printedYonedaMap C).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv a, SSet.yonedaEquiv b)) =
      (nerveHomDiagram (realizationSingularCategory_kanComplex C) (a ≫ oppositeNerveUnit C)
        (b ≫ realizationSingularNerveUnit C)).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) := by
  have h := map_mappingSpaceDiagram (lift a b) (fst C.op C) (snd C.op C)
  rw [← printedYonedaMap_eq_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd] at h
  refine Eq.trans ?_ (congrArg (fun m ↦ m.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) h)
  change _ = (printedYonedaMap C).app (op ⦋1⦌)
    (ULift.up ((lift a b).app _ (SSet.yonedaEquiv (𝟙 _))))
  congr 2

/-- The restriction of `j(x)` along `g` is precomposition with `g`. -/
private theorem restrictionEdge_yoneda {d c : C _⦋0⦌} (x : C _⦋0⦌) (g : C.Edge d c) :
    (restrictionEdge (printedYonedaVertex x) g).edge =
      (spacesEdgeOfHom (X := homSpace c x) (Y := homSpace d x)
        (ObjectProperty.homMk (precomposeVertex (singularEdgePoint g) _))).edge := by
  let e := realizationSingularNerveEdge g
  have h : (restrictionEdge (printedYonedaVertex x) g).edge = (printedYonedaMap C).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm g.edge)),
        SSet.yonedaEquiv (SSet.const x))) := by
    rw [opEdgeMap_edge, Equiv.apply_symm_apply]
    refine (congrArg (fun m ↦ m.app (op ⦋1⦌) (uliftEdge (opEdge g)).edge)
      (printedYonedaPresheaf_eq_restriction x)).trans ?_
    change (printedYonedaMap C).app (op ⦋1⦌) ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u}
      C.op C).app (op ⦋1⦌) (_, _)) = _
    rw [liftedProduct_apply]
    rfl
  rw [h, printedYonedaMap_edge]
  have h₁ : opEdgeMap (SSet.yonedaEquiv.symm g.edge) ≫ oppositeNerveUnit C = e.op.val := by
    rw [oppositeNerveUnit, ← Category.assoc, ← opEdgeMap_comp]
    rfl
  have h₂ : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) ≫ realizationSingularNerveUnit C =
      SSet.const ((coherentNerveVertexEquiv (RS C)).symm (printedYonedaObject x)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (realizationSingularNerveUnit_vertex x)
  rw [h₁, h₂]
  exact nerveHomDiagram_edge_precompose _ _ e.op (singularEdgePoint g)
    ((coherentNerveEdgeEquiv_op e).trans (coherentNerveEdgeEquiv_realizationSingularNerveEdge g))

/-- The value of `j(g)` at `x` is postcomposition with `g`. -/
private theorem valueEdge_yoneda {d c : C _⦋0⦌} (x : C _⦋0⦌) (g : C.Edge d c) :
    (valueEdge (yonedaEdge g) x).edge =
      (spacesEdgeOfHom (X := homSpace x d) (Y := homSpace x c)
        (ObjectProperty.homMk
          ((ρ_ _).inv ≫ _ ◁ singularEdgePoint g ≫ eComp SSet.{u} _ _ _))).edge := by
  let e := realizationSingularNerveEdge g
  have h : (valueEdge (yonedaEdge g) x).edge = (printedYonedaMap C).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm x)),
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm g.edge))) := by
    change (printedYonedaEmbedding C ≫ evalAtVertex (printedYonedaEvaluationVertex x)
      spaces.{u}).app (op ⦋1⦌) (ULift.up g.edge) = _
    rw [comp_evalAtVertex, printedYonedaEmbedding, uncurry_curry, Equiv.apply_symm_apply]
    change (printedYonedaMap C).app (op ⦋1⦌) ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u}
      C.op C).app (op ⦋1⦌) (_, _)) = _
    rw [liftedProduct_apply]
    rfl
  rw [h, printedYonedaMap_edge]
  have h₁ : (SSet.const (SSet.opObjEquiv.symm x) : (Δ[1] : SSet.{u}) ⟶ C.op) ≫ oppositeNerveUnit C =
      SSet.const ((coherentNerveVertexEquiv (O (RS C))).symm (op (printedYonedaObject x))) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (oppositeNerveUnit_vertex x)
  rw [h₁]
  exact nerveHomDiagram_edge_postcompose _ e (singularEdgePoint g)
    (coherentNerveEdgeEquiv_realizationSingularNerveEdge g)


/-! ### Path components of the values -/

/-- The path components of the value of a presheaf, as a functor on the homotopy category. -/
private abbrev valueFunctor (x : C _⦋0⦌) : (presheaves C).HomotopyCategory ⥤ Type u :=
  mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) ⋙ spacesπ₀

/-- The two descriptions of the value `F(x)` have the same path components. -/
private def valueIso (F : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    (valueFunctor x).obj (HomotopyCategory.mk F) ≅ π₀ (kanValue F x).obj :=
  spacesπ₀.mapIso (eqToIso (congrArg HomotopyCategory.mk (eval_eq F x)))

private theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : X.Edge x y) (hx : x = x')
    (hy : y = y') : eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk (e.ofEq hx hy) =
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem valueIso_naturality {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F)
    (x : C _⦋0⦌) (s : (valueFunctor x).obj (HomotopyCategory.mk F')) :
    (valueIso F x).hom ((valueFunctor x).map (homMk p) s) =
      mapπ₀ (kanValueMap p x).hom ((valueIso F' x).hom s) := by
  have h := congrArg spacesπ₀.map (homMk_ofEq (p.map (evalAtVertex
    (printedYonedaEvaluationVertex x) spaces.{u})) (eval_eq F' x) (eval_eq F x))
  rw [Functor.map_comp, Functor.map_comp] at h
  refine (ConcreteCategory.congr_hom h s).symm.trans ?_
  exact spacesπ₀_map_homMk (valueEdge p x) _

/-- Restriction maps commute with maps of presheaves, on path components. -/
theorem mapπ₀_kanRestriction_kanValueMap {F' F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge F' F)
    {d c : C _⦋0⦌} (g : C.Edge d c) (s : π₀ (kanValue F' c).obj) :
    mapπ₀ (kanRestriction F g).hom (mapπ₀ (kanValueMap p c).hom s) =
      mapπ₀ (kanValueMap p d).hom (mapπ₀ (kanRestriction F' g).hom s) := by
  have h := congrArg spacesπ₀.map (restrictionEdge_naturality p g)
  rw [Functor.map_comp, Functor.map_comp] at h
  refine ((spacesπ₀_map_homMk _ _).symm.trans (congrArg (spacesπ₀.map _)
    (spacesπ₀_map_homMk (valueEdge p c) s).symm)).trans ?_
  refine (ConcreteCategory.congr_hom h s).symm.trans ?_
  exact (congrArg (spacesπ₀.map _) (spacesπ₀_map_homMk (restrictionEdge F' g) s)).trans
    (spacesπ₀_map_homMk (valueEdge p d) _)

private theorem kanValue_yoneda (x d : C _⦋0⦌) :
    kanValue (printedYonedaVertex x) d = homSpace d x :=
  ObjectProperty.FullSubcategory.ext (printedYonedaPresheaf_vertex x d)

/-- The component of `j(x)(d)` given by a vertex of the mapping space from `d` to `x`. -/
private def pointClass {x d : C _⦋0⦌}
    (v : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject x) _⦋0⦌) :
    π₀ (kanValue (printedYonedaVertex x) d).obj :=
  cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_yoneda x d).symm) (π₀.mk v)

private theorem mapπ₀_spacesHom_of_edge_eq {a b : spaces.{u} _⦋0⦌} (e : spaces.{u}.Edge a b)
    {X Y : KanCat.{u}} (m : X ⟶ Y) (h : e.edge = (spacesEdgeOfHom m).edge)
    (hX : X = spaces.vertexEquiv a) (hY : Y = spaces.vertexEquiv b) (s : π₀ X.obj) :
    mapπ₀ (spacesHom e).hom (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hX) s) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) hY) (mapπ₀ m.hom s) := by
  obtain rfl : a = spaces.ofKan X := spaces.vertexEquiv.injective hX.symm
  obtain rfl : b = spaces.ofKan Y := spaces.vertexEquiv.injective hY.symm
  obtain rfl : e = spacesEdgeOfHom m := Edge.ext h
  rw [spacesHom_spacesEdgeOfHom]
  rfl

/-- The restriction of the identity of `c` along `g` is the component of `g`. -/
private theorem mapπ₀_kanRestriction_pointClass {d c : C _⦋0⦌} (g : C.Edge d c) :
    mapπ₀ (kanRestriction (printedYonedaVertex c) g).hom (pointClass (printedYonedaIdentity c)) =
      pointClass (SSet.unitHomEquiv _ (singularEdgePoint g)) := by
  refine (mapπ₀_spacesHom_of_edge_eq _ _ (restrictionEdge_yoneda c g) (kanValue_yoneda c c).symm
    (kanValue_yoneda c d).symm _).trans (congrArg (cast _) ?_)
  rw [mapπ₀_mk]
  exact congrArg π₀.mk (cmp_id (B := RS C) (SSet.unitHomEquiv _ (singularEdgePoint g)))

/-- The map `j(g)` sends the identity of `d` to the component of `g`. -/
private theorem mapπ₀_kanValueMap_pointClass {d c : C _⦋0⦌} (g : C.Edge d c) :
    mapπ₀ (kanValueMap (yonedaEdge g) d).hom (pointClass (printedYonedaIdentity d)) =
      pointClass (SSet.unitHomEquiv _ (singularEdgePoint g)) := by
  refine (mapπ₀_spacesHom_of_edge_eq _ _ (valueEdge_yoneda d g) (kanValue_yoneda d d).symm
    (kanValue_yoneda c d).symm _).trans (congrArg (cast _) ?_)
  rw [mapπ₀_mk]
  exact congrArg π₀.mk (id_cmp (B := RS C) (SSet.unitHomEquiv _ (singularEdgePoint g)))

/-- Every component of the mapping space from `d` to `c` is the component of an edge. -/
private theorem exists_singularEdgePoint [C.Quasicategory] {d c : C _⦋0⦌}
    (v : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c) _⦋0⦌) :
    ∃ g : C.Edge d c, π₀.mk (SSet.unitHomEquiv _ (singularEdgePoint g)) = π₀.mk v := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let w := (SSet.unitHomEquiv _).symm v
  let j := (realizationSingularUnit C).map (RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso d) (RightMappingComparison.vertex coherentRealization
      coherentRealizationObjectsIso c)
  have : IsIso (Q.map j) := isIso_realizationSingularUnit_map C _ _
  obtain ⟨g, hg⟩ : ∃ g : C.Edge d c, homotopyEnrichmentEdge g =
      Functor.LaxMonoidal.ε Q ≫ Q.map w ≫ inv (Q.map j) := by
    obtain ⟨f, rfl, rfl, h⟩ := exists_homotopyEnrichmentEdge d c
      (Functor.LaxMonoidal.ε Q ≫ Q.map w ≫ inv (Q.map j))
    rw [eqToHom_refl, Category.comp_id] at h
    refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, Eq.trans ?_ h⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    · simp only [homotopyEnrichmentEdge, SimplicialMap.homotopyEnrichmentEdge, Edge.mk_edge,
        Equiv.symm_apply_apply]
  rw [homotopyEnrichmentEdge_eq_realizedEdgePoint] at hg
  have h : Q.map (singularEdgePoint g) = Q.map w := by
    have h' := (cancel_epi _).1 hg
    rw [singularEdgePoint, Functor.map_comp]
    refine (congrArg (· ≫ Q.map j) h').trans ?_
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let e := Localization.fac π₀Functor.{u}
    simplicialGeometricWeakEquivalences_invertedBy_components Q
  have h' : π₀Functor.map (singularEdgePoint g) = π₀Functor.map w := by
    rw [← NatIso.naturality_1 e, ← NatIso.naturality_1 e, Functor.comp_map, Functor.comp_map, h]
  refine ⟨g, (ConcreteCategory.congr_hom h' (π₀.mk PUnit.unit)).trans ?_⟩
  exact congrArg π₀.mk ((SSet.unitHomEquiv _).apply_symm_apply v)


/-! ### The Yoneda bijection -/

/-- The path component of the identity of `c` in `j(c)(c) = Map(c, c)`. -/
def yonedaPoint (c : C _⦋0⦌) : π₀ (kanValue (printedYonedaVertex c) c).obj :=
  pointClass (printedYonedaIdentity c)

/-- The path component of `F(c)` given by a homotopy class of maps `η : j(c) ⟶ F`: the image of the
identity of `c` under `η`. -/
def yonedaClass {c : C _⦋0⦌} {F : (presheaves C) _⦋0⦌}
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F) :
    π₀ (kanValue F c).obj :=
  (valueIso F c).hom ((valueFunctor c).map η ((valueIso _ c).inv (yonedaPoint c)))

/-- The class of the edge `p : j(c) ⟶ F` is the image of the identity under `p`. -/
theorem yonedaClass_homMk {c : C _⦋0⦌} {F : (presheaves C) _⦋0⦌}
    (p : (presheaves C).Edge (printedYonedaVertex c) F) :
    yonedaClass (homMk p) = mapπ₀ (kanValueMap p c).hom (yonedaPoint c) := by
  rw [yonedaClass, valueIso_naturality]
  exact congrArg _ (ConcreteCategory.congr_hom (valueIso _ c).inv_hom_id _)

/-- **Naturality in the presheaf.** Composition with `p : F' ⟶ F` corresponds to the map
`π₀ F'(c) ⟶ π₀ F(c)`. -/
theorem yonedaClass_comp {c : C _⦋0⦌} {F' F : (presheaves C) _⦋0⦌}
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F')
    (p : (presheaves C).Edge F' F) :
    yonedaClass (η ≫ homMk p) = mapπ₀ (kanValueMap p c).hom (yonedaClass η) := by
  rw [yonedaClass, Functor.map_comp]
  exact valueIso_naturality p c _

/-- **Naturality in the object.** Composition with `j(g) : j(d) ⟶ j(c)` corresponds to the
restriction `π₀ F(c) ⟶ π₀ F(d)` along `g`. -/
theorem yonedaClass_yonedaEdge_comp {d c : C _⦋0⦌} (g : C.Edge d c) {F : (presheaves C) _⦋0⦌}
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F) :
    yonedaClass (homMk (yonedaEdge g) ≫ η) = mapπ₀ (kanRestriction F g).hom (yonedaClass η) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨p, rfl⟩ : ∃ p : (presheaves C).Edge (printedYonedaVertex c) F, homMk p = η :=
    exists_edge_of_homotopyCategory_hom η
  rw [yonedaClass_comp, yonedaClass_homMk, yonedaClass_homMk, mapπ₀_kanRestriction_kanValueMap]
  exact congrArg _ ((mapπ₀_kanValueMap_pointClass g).trans (mapπ₀_kanRestriction_pointClass g).symm)

/-- Every component of `F(c)` is the class of a unique homotopy class of maps `j(c) ⟶ F`. -/
theorem bijective_yonedaClass [C.Quasicategory] (c : C _⦋0⦌) (F : (presheaves C) _⦋0⦌) :
    Function.Bijective (yonedaClass (c := c) (F := F)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex c
  -- The universal class `u'` is the class of an edge `g`, hence the restriction of the class of
  -- the identity along `g`.
  let u' : π₀ (kanValue (printedYonedaVertex c) c).obj := (valueIso _ c).hom (Y.homEquiv (𝟙 _))
  have hY {F : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge (printedYonedaVertex c) F) :
      (valueIso F c).hom (Y.homEquiv (homMk p)) = mapπ₀ (kanValueMap p c).hom u' := by
    rw [Y.homEquiv_eq]
    exact valueIso_naturality p c _
  obtain ⟨g, hg⟩ : ∃ g : C.Edge c c, yonedaClass (homMk (yonedaEdge g)) = u' := by
    obtain ⟨v, hv⟩ := π₀.mk_surjective (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_yoneda c c)) u')
    obtain ⟨g, hg⟩ := exists_singularEdgePoint v
    refine ⟨g, (yonedaClass_homMk _).trans ((mapπ₀_kanValueMap_pointClass g).trans ?_)⟩
    rw [pointClass, hg, hv, cast_cast, cast_eq]
  have hinj {F : (presheaves C) _⦋0⦌} : Function.Injective (yonedaClass (c := c) (F := F)) := by
    intro η η' h
    obtain ⟨p, rfl⟩ : ∃ p : (presheaves C).Edge (printedYonedaVertex c) F, homMk p = η :=
      exists_edge_of_homotopyCategory_hom η
    obtain ⟨p', rfl⟩ : ∃ p : (presheaves C).Edge (printedYonedaVertex c) F, homMk p = η' :=
      exists_edge_of_homotopyCategory_hom η'
    apply Y.homEquiv.injective
    apply (valueIso F c).toEquiv.injective
    refine (hY p).trans (Eq.trans ?_ (hY p').symm)
    rw [← hg, ← yonedaClass_comp, ← yonedaClass_comp, yonedaClass_yonedaEdge_comp,
      yonedaClass_yonedaEdge_comp, h]
  refine ⟨hinj, fun s ↦ ?_⟩
  let φ : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F :=
    Y.homEquiv.symm ((valueIso F c).inv s)
  obtain ⟨p, hp⟩ : ∃ p : (presheaves C).Edge (printedYonedaVertex c) F, homMk p = φ :=
    exists_edge_of_homotopyCategory_hom φ
  refine ⟨homMk (yonedaEdge g) ≫ homMk p, ?_⟩
  rw [yonedaClass_comp, hg]
  refine (hY p).symm.trans ((congrArg (fun φ ↦ (valueIso F c).hom (Y.homEquiv φ)) hp).trans ?_)
  exact (congrArg _ (Y.homEquiv.apply_symm_apply _)).trans
    (ConcreteCategory.congr_hom (valueIso F c).inv_hom_id s)

/-- **The Yoneda lemma on path components.** Homotopy classes of maps `j(c) ⟶ F` correspond to path
components of `F(c)`, by evaluation at the identity of `c`. The bijection is natural in `F`
(`yonedaClass_comp`) and in `c` (`yonedaClass_yonedaEdge_comp`). -/
@[expose] def yonedaClassEquiv [C.Quasicategory] (c : C _⦋0⦌) (F : (presheaves C) _⦋0⦌) :
    (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F) ≃
      π₀ (kanValue F c).obj :=
  Equiv.ofBijective _ (bijective_yonedaClass c F)

@[simp]
theorem yonedaClassEquiv_apply [C.Quasicategory] {c : C _⦋0⦌} {F : (presheaves C) _⦋0⦌}
    (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶ HomotopyCategory.mk F) :
    yonedaClassEquiv c F η = yonedaClass η := rfl

/-- **Lifting is a condition on path components.** A map `φ : j(c) ⟶ F` lifts along `p : F' ⟶ F`
exactly when its class in `π₀ F(c)` is in the image of `π₀ F'(c)`. -/
theorem exists_comp_eq_iff_yonedaClass_mem_range [C.Quasicategory] {F' F : (presheaves C) _⦋0⦌}
    (p : (presheaves C).Edge F' F) {c : C _⦋0⦌} (φ : HomotopyCategory.mk (X := presheaves C)
      (printedYonedaVertex c) ⟶ HomotopyCategory.mk F) :
    (∃ k, k ≫ homMk p = φ) ↔ yonedaClass φ ∈ Set.range (mapπ₀ (kanValueMap p c).hom) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨yonedaClass k, (yonedaClass_comp k p).symm⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (bijective_yonedaClass c F').2 s
    exact ⟨k, (bijective_yonedaClass c F).1 ((yonedaClass_comp k p).trans hs)⟩

end presheaves

end

end HigherToposTheory
