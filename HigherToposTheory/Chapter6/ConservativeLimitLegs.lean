module

public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter6.CatInfinityLimitLegs
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.MonomorphismColimitFactorization
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# The legs of a limit of ∞-categories are jointly conservative

Let `q` be a limit cone in `Cat∞`. A morphism of the limit is an equivalence as soon as its images
under all legs of `q` are equivalences (`isEquivalenceEdge_of_isLimitDiagram`). A morphism is an
equivalence if and only if the functor from `Δ¹` that it defines extends to the walking isomorphism.
This extension problem is solved in the limit if it is solved for each leg
(`exists_areHomotopic_comp_of_isLimitDiagram`), since `Δ¹ ⟶ coherentIso` is a monomorphism of
`Cat∞ᵒᵖ`.
-/

public section

open scoped SSet.modelCategoryQuillen
open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open LeftExactInfinityCategories

noncomputable section

/-! ### The legs of the opposite cone -/

private theorem opObjEquiv_symm_yonedaEquiv {X : SSet.{u}} {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ X) :
    (SSet.opObjEquiv.symm (SSet.yonedaEquiv f) : X.op _⦋n⦌) =
      SSet.yonedaEquiv ((stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map f) := by
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv.symm (f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) =
    SSet.opObjEquiv.symm (f.app (op ⦋n⦌) (SSet.opObjEquiv
      ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))))
  congr 2
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact (Fin.rev_rev i).symm

private theorem interval_op_join (s : (Δ[1] : SSet.{u}) ≅
      LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) :
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map s.hom ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0]).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.opIso ⦋0⦌).hom ×ₘ (stdSimplex.opIso ⦋0⦌).hom) = s.hom := by
  let e : (Δ[1] : SSet.{u}) ≅ Δ[1] := (stdSimplex.opIso ⦋1⦌).symm ≪≫
    SSet.opFunctor.mapIso s ≪≫ simplicialJoinOpIso (Δ[0] : SSet.{u}) Δ[0] ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((stdSimplex.opIso ⦋0⦌).prod (stdSimplex.opIso ⦋0⦌)) ≪≫ s.symm
  have he : e.hom = 𝟙 _ := by
    obtain ⟨f, hf⟩ := (stdSimplex.{u}).map_surjective (X := ⦋1⦌) (Y := ⦋1⦌) e.hom
    have : IsIso ((stdSimplex.{u}).map f) := by rw [hf]; infer_instance
    have : IsIso f := isIso_of_fully_faithful stdSimplex.{u} f
    rw [← hf, SimplexCategory.eq_id_of_isIso f, CategoryTheory.Functor.map_id]
  rw [← cancel_mono s.inv, Iso.hom_inv_id]
  refine Eq.trans ?_ he
  simp only [Category.assoc]
  rfl

private theorem leg_op_join {K : SSet.{u}} (k : K _⦋0⦌) (s : (Δ[1] : SSet.{u}) ≅
      LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) :
    s.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.const (SSet.opObjEquiv.symm k) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (s.hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k)) ≫ (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
  have hk : SSet.opFunctor.map (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) =
      (stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const (SSet.opObjEquiv.symm k) := by
    rw [SSet.comp_const]
    rfl
  have hn := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u}))
    (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)
  rw [CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc (SSet.opFunctor.map _)
    (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom, hn]
  conv_lhs => rw [← interval_op_join s]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp,
    prod_comp, hk]
  simp only [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The leg of the opposite of a limit cone is the opposite of the leg. -/
theorem colimitConeLeg_oppositeLimitConeDiagram_edge {K C : SSet.{u}}
    (q : simplicialLeftCone K ⟶ C) (k : K _⦋0⦌) :
    (colimitConeLeg (oppositeLimitConeDiagram q) (SSet.opObjEquiv.symm k)).edge =
      SSet.opObjEquiv.symm (limitConeLeg q k).edge := by
  have h : (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const (SSet.opObjEquiv.symm k) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k)) ≫
          (simplicialLeftConeOpIso K).hom :=
    leg_op_join k (simplicialJoinStdIso.{u} 0 0).symm
  refine (colimitConeLeg_edge _ _).trans (Eq.trans ?_
    (congrArg SSet.opObjEquiv.symm (limitConeLeg_edge q k)).symm)
  rw [opObjEquiv_symm_yonedaEquiv]
  refine congrArg SSet.yonedaEquiv ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ oppositeLimitConeDiagram q) h).trans ?_)
  have hc : (simplicialLeftConeOpIso K).hom ≫ oppositeLimitConeDiagram q =
      SSet.opFunctor.map q := Iso.hom_inv_id_assoc _ _
  refine (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ hc).trans ?_)))
  exact (SSet.opFunctor.map_comp _ _).symm.trans (congrArg _ (Category.assoc _ _ _))

private theorem inr_op_join (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}) =
      ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K)) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
  rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _), simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- The cone point of the opposite of a limit cone is the opposite of the cone point. -/
theorem colimitConeApex_oppositeLimitConeDiagram {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C) :
    colimitConeApex (oppositeLimitConeDiagram q) = SSet.opObjEquiv.symm (limitConeApex q) := by
  rw [opObjEquiv_symm_yonedaEquiv]
  refine congrArg SSet.yonedaEquiv ?_
  have hc : (simplicialLeftConeOpIso K).hom ≫ oppositeLimitConeDiagram q =
      SSet.opFunctor.map q := Iso.hom_inv_id_assoc _ _
  refine (congrArg (· ≫ oppositeLimitConeDiagram q) (inr_op_join K)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg _ hc).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg _ (SSet.opFunctor.map_comp _ _).symm)

/-! ### Factorizations, in terms of simplices -/

private theorem exists_twoSimplex_of_isColimitDiagram {K D : SSet.{u}} [D.Quasicategory]
    {q : simplicialRightCone K ⟶ D} (hq : IsColimitDiagram q) {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsMonomorphism e) (σ : D _⦋1⦌) (hσ : D.δ 1 σ = colimitConeApex q)
    (hσ' : D.δ 0 σ = y)
    (h : ∀ k : K _⦋0⦌, ∃ s t : D _⦋2⦌, D.δ 2 s = (colimitConeLeg q k).edge ∧ D.δ 0 s = σ ∧
      D.δ 0 t = e.edge ∧ D.δ 1 t = D.δ 1 s) :
    ∃ t : D _⦋2⦌, D.δ 0 t = e.edge ∧ D.δ 1 t = σ := by
  let σ' : Edge (colimitConeApex q) y := Edge.mk σ hσ hσ'
  have d₁₁ (s : D _⦋2⦌) : D.δ 1 (D.δ 1 s) = D.δ 1 (D.δ 2 s) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ D (i := 1) (j := 1) le_rfl) s).symm
  have d₀₁ (s : D _⦋2⦌) : D.δ 0 (D.δ 1 s) = D.δ 0 (D.δ 0 s) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ D (i := 0) (j := 0) le_rfl) s)
  have d₀₂ (s : D _⦋2⦌) : D.δ 0 (D.δ 2 s) = D.δ 1 (D.δ 0 s) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ D (i := 0) (j := 1) (by decide)) s)
  obtain ⟨g, hg⟩ := hq.exists_factorization_of_isMonomorphism e he σ' fun k ↦ by
    obtain ⟨s, t, h₁, h₂, h₃, h₄⟩ := h k
    let c : Edge ((colimitConeDiagram q).app _ k) y := Edge.mk (D.δ 1 s)
      ((d₁₁ s).trans ((congrArg (D.δ 1) h₁).trans (colimitConeLeg q k).src_eq))
      ((d₀₁ s).trans ((congrArg (D.δ 0) h₂).trans hσ'))
    let g : Edge ((colimitConeDiagram q).app _ k) x := Edge.mk (D.δ 2 t)
      ((d₁₁ t).symm.trans ((congrArg (D.δ 1) h₄).trans c.src_eq))
      ((d₀₂ t).trans ((congrArg (D.δ 1) h₃).trans e.src_eq))
    exact ⟨homMk g, (HomotopyCategory.homMk_comp_homMk
      (show Edge.CompStruct g e c from Edge.CompStruct.mk t rfl h₃ h₄)).trans
      (HomotopyCategory.homMk_comp_homMk
        (show Edge.CompStruct (colimitConeLeg q k) σ' c from Edge.CompStruct.mk s h₁ h₂ rfl)).symm⟩
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg
  exact ⟨t.simplex, t.d₀, t.d₁⟩

/-- **Factorization of a map into a limit.** -/
private theorem exists_twoSimplex_of_isLimitDiagram {K D D' : SSet.{u}} [D.Quasicategory]
    [D'.Quasicategory] (φ : D.op ≅ D')
    {q : simplicialLeftCone K ⟶ D} (hq : IsLimitDiagram q) {x y : D' _⦋0⦌}
    (e' : Edge x y) (he : IsMonomorphism e') (e : D _⦋1⦌)
    (hee : φ.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm e) = e'.edge)
    (σ : D _⦋1⦌) (hσ : D.δ 0 σ = limitConeApex q)
    (hσ' : D.δ 1 σ = D.δ 1 e)
    (h : ∀ k : K _⦋0⦌, ∃ s t : D _⦋2⦌, D.δ 0 s = (limitConeLeg q k).edge ∧ D.δ 2 s = σ ∧
      D.δ 2 t = e ∧ D.δ 1 t = D.δ 1 s) :
    ∃ t : D _⦋2⦌, D.δ 2 t = e ∧ D.δ 1 t = σ := by
  have : D.op.Quasicategory := quasicategory_op
  let ψ (n : ℕ) (s : D _⦋n⦌) : D' _⦋n⦌ := φ.hom.app (op ⦋n⦌) (SSet.opObjEquiv.symm s)
  have hψ (n : ℕ) (i : Fin (n + 2)) (s : D _⦋n + 1⦌) : D'.δ i (ψ _ s) = ψ _ (D.δ i.rev s) := by
    refine (NatTrans.naturality_apply φ.hom (SimplexCategory.δ i).op _).symm.trans ?_
    refine congrArg (φ.hom.app (op ⦋n⦌)) ((SSet.op_δ D i _).trans ?_)
    rw [Equiv.apply_symm_apply]
  have hinj (n : ℕ) : Function.Bijective (ψ n) :=
    ((isIso_iff_bijective (φ.hom.app (op ⦋n⦌))).1 inferInstance).comp
      SSet.opObjEquiv.symm.bijective
  let q' : simplicialRightCone K.op ⟶ D' := oppositeLimitConeDiagram q ≫ φ.hom
  have hq' : IsColimitDiagram q' :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso φ.hom) _).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  have hleg (k : K _⦋0⦌) : (colimitConeLeg q' (SSet.opObjEquiv.symm k)).edge =
      ψ 1 (limitConeLeg q k).edge := by
    refine Eq.trans ?_ (congrArg (φ.hom.app (op ⦋1⦌))
      (colimitConeLeg_oppositeLimitConeDiagram_edge q k))
    refine (colimitConeLeg_edge _ _).trans (Eq.trans ?_
      (congrArg (φ.hom.app (op ⦋1⦌)) (colimitConeLeg_edge _ _)).symm)
    rw [← SSet.yonedaEquiv_comp]
    rfl
  have hapex : colimitConeApex q' = ψ 0 (limitConeApex q) :=
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg (φ.hom.app (op ⦋0⦌))
        (colimitConeApex_oppositeLimitConeDiagram q)))
  obtain ⟨t, ht₀, ht₁⟩ := exists_twoSimplex_of_isColimitDiagram hq' e' he (ψ 1 σ)
    ((hψ 0 1 σ).trans ((congrArg (ψ 0) hσ).trans hapex.symm))
    ((hψ 0 0 σ).trans ((congrArg (ψ 0) hσ').trans ((hψ 0 0 e).symm.trans
      ((congrArg (D'.δ 0) hee).trans e'.tgt_eq)))) (fun k ↦ by
      obtain ⟨k, rfl⟩ := SSet.opObjEquiv.symm.surjective k
      obtain ⟨s, t, h₁, h₂, h₃, h₄⟩ := h k
      refine ⟨ψ 2 s, ψ 2 t, ?_, ?_, ?_, ?_⟩
      · exact (hψ 1 2 s).trans ((congrArg (ψ 1) h₁).trans (hleg k).symm)
      · exact (hψ 1 0 s).trans (congrArg (ψ 1) h₂)
      · exact (hψ 1 0 t).trans ((congrArg (ψ 1) h₃).trans hee)
      · exact (hψ 1 1 t).trans ((congrArg (ψ 1) h₄).trans (hψ 1 1 s).symm))
  obtain ⟨t, rfl⟩ := (hinj 2).surjective t
  exact ⟨t, (hinj 1).injective ((hψ 1 0 t).symm.trans (ht₀.trans hee.symm)),
    (hinj 1).injective ((hψ 1 1 t).symm.trans ht₁)⟩

/-! ### Edges of `Cat∞` -/

/-- The edge of `Cat∞` given by a functor between the ∞-categories at two vertices. -/
private theorem exists_edge_edgeFunctor_eq {x y : catInfinity.{u} _⦋0⦌}
    (f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) :
    ∃ e : Edge x y, edgeFunctor e = f ∧
      SSet.yonedaEquiv.symm e.edge = ((catInfinity.edgeEquiv _ _).symm f).val := by
  let c := (catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm f
  let e : Edge x y := (functorEdge f).ofEq (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  have he : SSet.yonedaEquiv.symm e.edge = c.val := Equiv.symm_apply_apply _ _
  refine ⟨e, ?_, he⟩
  have hc : edgeToCoherent e = c := Subtype.ext he
  exact (congrArg _ hc).trans (Equiv.apply_symm_apply _ _)

private theorem nonempty_compStruct_of_areHomotopic {x y z : catInfinity.{u} _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (h : AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂)) :
    Nonempty (Edge.CompStruct e₁ e₂ e₃) := by
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (homMk e₁ ≫ homMk e₂)
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hc.symm
  apply ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
  rw [← hc]
  exact (homMk_eq_iff_areHomotopic_edgeFunctor _ _).2
    ((areHomotopic_edgeFunctor_of_compStruct t).trans h.symm)

private theorem intervalPathSubsingleton : Subsingleton
    (SimplicialThickening.Path (coherentIntervalSource.{u}).as coherentIntervalTarget.as) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
    exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁

set_option backward.isDefEq.respectTransparency false in
/-- Under the isomorphism of `Cat∞ᵒᵖ` with the nerve of the opposite simplicial category, the
opposite of the edge of a functor `F` is the edge of the point `F` of the mapping space. -/
private theorem oppositeIso_edge {C D : SmallQuasicategory.{u}} (F : C.1 ⟶ D.1) :
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map ((catInfinity.edgeEquiv C D).symm F).val ≫
      catInfinity.oppositeIso.{u}.hom = (coherentNerveEdgeOfPoint
        (C := ambientOppositeQuasicategories.{u}) (b := op D) (c := op C)
          (catInfinity.homPointEquiv C D F)).val := by
  let n : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D :=
    (catInfinity.edgeEquiv C D).symm F
  let e := n.val
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e ≫ catInfinity.oppositeIso.{u}.hom
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{u}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← opObjEquiv_symm_yonedaEquiv]
  let G : NativeCoherentOpposite.O (cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶
      ambientOppositeQuasicategories.{u} := enrichedOppositeFunctor (SSet.yonedaEquiv e)
  have hE' : SSet.yonedaEquiv e' = NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌ ≫ G := by
    rw [hY]
    rfl
  have h₀ : (SSet.yonedaEquiv e').obj coherentIntervalSource = op D := by
    rw [hE']
    exact congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2)
  have h₁ : (SSet.yonedaEquiv e').obj coherentIntervalTarget = op C := by
    rw [hE']
    exact congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1)
  let n' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u}) (op D) (op C) :=
    ⟨e', (coherentNerveEdge_source e').trans h₀, (coherentNerveEdge_target e').trans h₁⟩
  have hn : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op D) (op C) n' =
      coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u}) C D n := by
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    have r₀ : (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := rfl
    have r₁ : (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌) (G := G)
      (H := SSet.yonedaEquiv e') hE'.symm r₀ r₁
      (show G.obj (op coherentIntervalTarget) = op D from
        congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2))
      (show G.obj (op coherentIntervalSource) = op C from
        congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1)) h₀ h₁
    change _ ≫ RightMappingComparison.homMap (SSet.yonedaEquiv e') _ _ = _
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{u + 1}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{u + 1} ⦋1⦌) r₀ r₁ =
        coherentIntervalPathIso.{u + 1}.hom := by
      let := intervalPathSubsingleton.{u + 1}
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    refine (congrArg (· ≫ _) hPath).trans ?_
    rfl
  change n'.val = _
  refine congrArg Subtype.val ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u})
    (op D) (op C)).injective (hn.trans ?_))
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  refine (catInfinity.homVertexEquiv C D).injective
    (((catInfinity.edgeEquiv C D).apply_symm_apply F).trans ?_)
  rw [catInfinity.homVertexEquiv, Equiv.trans_apply]
  exact ((congrArg _ (Equiv.symm_apply_apply _ _)).trans
    ((catInfinity.homPointEquiv C D).symm_apply_apply F)).symm

/-- **Extensions of functors into a limit.** Let `q` be a limit cone in `Cat∞` and `i : A ⟶ B` an
anodyne map from an ∞-category to a Kan complex. A functor from `A` to the limit extends along `i`,
up to homotopy, as soon as its composites with the legs of `q` do. -/
theorem exists_areHomotopic_comp_of_isLimitDiagram {K : SSet.{u + 1}}
    {q : simplicialLeftCone K ⟶ catInfinity.{u}} (hq : IsLimitDiagram q)
    {x y : catInfinity.{u} _⦋0⦌}
    (i : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) [Mono i]
    (hi : anodyneExtensions i) [(catInfinity.vertexEquiv y).1.KanComplex]
    (s : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv (limitConeApex q)).1)
    (h : ∀ k : K _⦋0⦌, ∃ g, AreHomotopic (s ≫ edgeFunctor (limitConeLeg q k)) (i ≫ g)) :
    ∃ g, AreHomotopic s (i ≫ g) := by
  obtain ⟨e, he, he'⟩ := exists_edge_edgeFunctor_eq i
  obtain ⟨σ, hσ, -⟩ := exists_edge_edgeFunctor_eq s
  let e' := Edge.mk' (X := ambientOppositeCatInfinity.{u})
    (catInfinity.oppositeIso.{u}.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm e.edge))
  have hmono : IsMonomorphism e' := by
    refine isMonomorphism_ambientOpposite_of_anodyne i hi e' ?_
    rw [← oppositeIso_edge i, ← he']
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
      ← opObjEquiv_symm_yonedaEquiv, Equiv.apply_symm_apply]
    rfl
  obtain ⟨t, ht₂, ht₁⟩ := exists_twoSimplex_of_isLimitDiagram catInfinity.oppositeIso.{u} hq e'
    hmono e.edge rfl σ.edge σ.tgt_eq (σ.src_eq.trans e.src_eq.symm) (fun k ↦ by
      obtain ⟨g, hg⟩ := h k
      obtain ⟨g', hg', -⟩ := exists_edge_edgeFunctor_eq g
      obtain ⟨c, hc, -⟩ := exists_edge_edgeFunctor_eq (s ≫ edgeFunctor (limitConeLeg q k))
      obtain ⟨a⟩ := nonempty_compStruct_of_areHomotopic (e₁ := σ) (e₂ := limitConeLeg q k)
        (e₃ := c) (by rw [hc, hσ]; exact .refl _)
      obtain ⟨b⟩ := nonempty_compStruct_of_areHomotopic (e₁ := e) (e₂ := g') (e₃ := c)
        (by rwa [hc, he, hg'])
      exact ⟨a.simplex, b.simplex, a.d₀, a.d₂, b.d₂, b.d₁.trans a.d₁.symm⟩)
  let g : Edge y (limitConeApex q) := Edge.mk (catInfinity.{u}.δ 0 t)
    ((ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ catInfinity.{u} (i := 0) (j := 1)
      (by decide)) t).symm.trans ((congrArg (catInfinity.{u}.δ 0) ht₂).trans e.tgt_eq))
    ((ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ catInfinity.{u} (i := 0) (j := 0)
      le_rfl) t).symm.trans ((congrArg (catInfinity.{u}.δ 0) ht₁).trans σ.tgt_eq))
  refine ⟨edgeFunctor g, ?_⟩
  rw [← he, ← hσ]
  exact areHomotopic_edgeFunctor_of_compStruct (Edge.CompStruct.mk t ht₂ rfl ht₁)

/-- The standard edge, as an ∞-category in the universe `u`. -/
private abbrev forwardEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem exists_extension_of_isEquivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    ∃ g : coherentIso.{u} ⟶ C, forwardEdge ≫ g = f :=
  (nonempty_invStruct_iff_exists_coherentIso_extension _).1
    ((isIso_homMk_iff_nonempty_invStruct _).1 hf)

/-- **The legs of a limit in `Cat∞` are jointly conservative.** A morphism of the limit whose
images under all legs are equivalences is an equivalence. -/
theorem isEquivalenceEdge_of_isLimitDiagram {K : SSet.{u + 1}}
    {q : simplicialLeftCone K ⟶ catInfinity.{u}} (hq : IsLimitDiagram q)
    (s : (Δ[1] : SSet.{u}) ⟶ (catInfinity.vertexEquiv (limitConeApex q)).1)
    (h : ∀ k : K _⦋0⦌, IsEquivalenceEdge (s ≫ edgeFunctor (limitConeLeg q k))) :
    IsEquivalenceEdge s := by
  have hJ : (coherentIso.{u}).KanComplex :=
    (HomotopicalAlgebra.fibration_iff _).2
      (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
        coherentIso.rlp_terminal_from)
  obtain ⟨x, hx⟩ := catInfinity.vertexEquiv.{u}.surjective ⟨Δ[1], inferInstance⟩
  obtain ⟨y, hy⟩ := catInfinity.vertexEquiv.{u}.surjective ⟨coherentIso, inferInstance⟩
  have key : ∀ (X Y : SmallQuasicategory.{u}) (_ : catInfinity.vertexEquiv x = X)
      (_ : catInfinity.vertexEquiv y = Y) (i : X.1 ⟶ Y.1) (_ : Mono i)
      (_ : anodyneExtensions i) (_ : Y.1.KanComplex)
      (s : X.1 ⟶ (catInfinity.vertexEquiv (limitConeApex q)).1)
      (_ : ∀ k : K _⦋0⦌, ∃ g, AreHomotopic (s ≫ edgeFunctor (limitConeLeg q k)) (i ≫ g)),
      ∃ g, AreHomotopic s (i ≫ g) := by
    rintro _ _ rfl rfl i _ hi _ s h
    exact exists_areHomotopic_comp_of_isLimitDiagram hq i hi s h
  have hm : Mono (forwardEdge.{u}) :=
    anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  have hC := (catInfinity.vertexEquiv (limitConeApex q)).2
  obtain ⟨g, hg⟩ := key _ _ hx hy forwardEdge.{u} hm anodyneExtensions_coherentIso_forwardEdge hJ s
    fun k ↦ by
      obtain ⟨g, hg⟩ := @exists_extension_of_isEquivalenceEdge _ (catInfinity.vertexEquiv _).2 _
        (h k)
      exact ⟨g, by rw [hg]; exact .refl _⟩
  refine (isEquivalenceEdge_iff_of_areHomotopic hg).2 ?_
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    ((nonempty_invStruct_iff_exists_coherentIso_extension _).2 ⟨g, rfl⟩)

end

end HigherToposTheory
