module

public import HigherToposTheory.Chapter5.CompactPresheaves
public import HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter4.InfinityColimitComparison
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Presheaves as Ind-objects of compact presheaves

[HTT Proposition 5.3.5.12, printed p. 408](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=426).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev DiagramCarrier (B : Type u) (d : SimplexCategoryᵒᵖ) :=
  B × (Σ n : ℕ, d.unop ⟶ ⦋n⦌)

/-- A fixed carrier for nondegenerate simplices gives fixed carriers in every degree. -/
private def diagramDegreeEmbedding {B : Type u} {K : SSet.{u}} (e : K.N ↪ B)
    (d : SimplexCategoryᵒᵖ) : K.obj d ↪ DiagramCarrier B d := by
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d :=
    fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  have hf : Function.Surjective f := by
    obtain ⟨⟨n⟩⟩ := d
    intro x
    obtain ⟨m, a, _, y, h⟩ := K.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.val y.property, a⟩, h.symm⟩
  let g : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) ↪ DiagramCarrier B d :=
    ⟨fun ⟨x, a⟩ ↦ ⟨e x, ⟨x.dim, a⟩⟩, by
      rintro ⟨x, a⟩ ⟨y, b⟩ h
      have hxy : x = y := e.injective (congrArg Prod.fst h)
      subst y
      cases Sigma.mk.inj_iff.mp (congrArg Prod.snd h) |>.2
      rfl⟩
  exact (Function.Embedding.ofSurjective f hf).trans g

/-- Encoding the degrees as subsets keeps the entire code, including the
simplicial operators and Yoneda labels, in the original universe. -/
private structure YonedaDiagramCode (A : SSet.{u}) (B : Type u) : Type u where
  carrier : (d : SimplexCategoryᵒᵖ) → Set (DiagramCarrier B d)
  map : ∀ {d e}, (d ⟶ e) → carrier d → carrier e
  map_id : ∀ d (x : carrier d), map (𝟙 d) x = x
  map_comp : ∀ {d e f} (a : d ⟶ e) (b : e ⟶ f) (x : carrier d), map (a ≫ b) x = map b (map a x)
  label : ∀ d, carrier d → A.obj d
  naturality : ∀ {d e} (a : d ⟶ e) (x : carrier d), A.map a (label d x) = label e (map a x)

private def YonedaDiagramCode.shape {A : SSet.{u}} {B : Type u}
    (D : YonedaDiagramCode A B) : SSet.{u} where
  obj d := D.carrier d
  map a := ↾(D.map a)
  map_id d := by apply ConcreteCategory.hom_ext; exact D.map_id d
  map_comp a b := by apply ConcreteCategory.hom_ext; exact D.map_comp a b

private def YonedaDiagramCode.diagram {A : SSet.{u}} {B : Type u}
    (D : YonedaDiagramCode A B) : D.shape ⟶ A where
  app d := ↾(D.label d)
  naturality _ _ a := by ext x; exact (D.naturality a x).symm

set_option backward.isDefEq.respectTransparency false in
private theorem exists_yonedaDiagramCode {A K : SSet.{u}} {B : Type u}
    (p : K ⟶ A) (e : K.N ↪ B) :
    ∃ (D : YonedaDiagramCode A B) (i : D.shape ≅ K), i.hom ≫ p = D.diagram := by
  let E (d : SimplexCategoryᵒᵖ) :=
    Equiv.ofInjective (diagramDegreeEmbedding e d) (diagramDegreeEmbedding e d).injective
  let D : YonedaDiagramCode A B :=
    { carrier := fun d ↦ Set.range (diagramDegreeEmbedding e d)
      map := fun {d f} a x ↦ E f (K.map a ((E d).symm x))
      map_id := fun d x ↦ by simp
      map_comp := fun a b x ↦ by simp
      label := fun d x ↦ p.app d ((E d).symm x)
      naturality := fun {d f} a x ↦ by
        simp only [Equiv.symm_apply_apply]
        exact (ConcreteCategory.congr_hom (p.naturality a) ((E d).symm x)).symm }
  let i : D.shape ≅ K := NatIso.ofComponents
    (fun d ↦ (E d).symm.toIso) fun {d f} a ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      exact (E f).symm_apply_apply _
  exact ⟨D, i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Maps into printed presheaves with prescribed vertices form a small type
whenever the given simplicial domain is degreewise small. -/
private theorem small_maps_to_printedPresheaves_fixed_vertices (A : SSet.{u})
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (v : K _⦋0⦌ → (printedPresheaves A) _⦋0⦌) :
    Small.{u} {f : K ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = v x} := by
  let O := (SSet.uliftFunctor.{u+1,u}).obj A.op
  let : FunctorToTypes.Small.{u} O := fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u+1} _))
  let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦ inferInstanceAs (Small.{u} (O.obj d × K.obj d))
  let w : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ :=
    fun (s, x) ↦ (evalAtVertex s spaces.{u}).app (op ⦋0⦌) (v x)
  let : Small.{u} _ := small_maps_to_spaces_fixed_vertices w
  let encode (f : {f : K ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = v x}) :
      {g : O ⊗ K ⟶ spaces.{u} // ∀ x, g.app (op ⦋0⦌) x = w x} :=
    ⟨uncurry f.val, fun ⟨s, x⟩ ↦ by
      change (uncurry f.val).app (op ⦋0⦌) (s, x) = (evalAtVertex s spaces.{u}).app (op ⦋0⦌) (v x)
      rw [uncurry_app_vertex, f.property]⟩
  exact small_of_injective (f := encode) fun f g h ↦
    Subtype.ext (uncurry_injective (congrArg Subtype.val h))

set_option backward.isDefEq.respectTransparency false in
private theorem small_printedPresheaf_simplices_fixed_vertices (A : SSet.{u})
    (d : SimplexCategoryᵒᵖ) (v : Fin (d.unop.len + 1) → (printedPresheaves A) _⦋0⦌) :
    Small.{u} {z : (printedPresheaves A).obj d // ∀ k, vertexAtSimplex z k = v k} := by
  obtain ⟨⟨n⟩⟩ := d
  let T := (Δ[n] : SSet.{u+1})
  let : FunctorToTypes.Small.{u} T := fun d ↦
    small_of_injective (stdSimplex.objEquiv (n := ⦋n⦌) (m := d)).injective
  let w : T _⦋0⦌ → (printedPresheaves A) _⦋0⦌ := v ∘ stdSimplex.obj₀Equiv
  let := small_maps_to_printedPresheaves_fixed_vertices A w
  let encode (z : {z : (printedPresheaves A) _⦋n⦌ // ∀ k, vertexAtSimplex z k = v k}) :
      {f : T ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = w x} :=
    ⟨SSet.yonedaEquiv.symm z.val, fun x ↦ by
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      change (SSet.yonedaEquiv.symm z.val).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)) = _
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
      simpa only [w, Function.comp_apply, Equiv.apply_symm_apply] using z.property k⟩
  exact small_of_injective (f := encode) fun a b h ↦
    Subtype.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h))

set_option backward.isDefEq.respectTransparency false in
private theorem small_printedPresheaf_endomorphisms (A : SSet.{u})
    (Y : (printedPresheaves A) _⦋0⦌) : Small.{u} (HomotopyCategory.mk Y ⟶ HomotopyCategory.mk Y) := by
  let := small_printedPresheaf_simplices_fixed_vertices A (op ⦋1⦌) (fun _ ↦ Y)
  let f (e : (printedPresheaves A).Edge Y Y) :
      {z : (printedPresheaves A) _⦋1⦌ // ∀ k, vertexAtSimplex z k = Y} :=
    ⟨e.edge, fun k ↦ by
      fin_cases k
      · change (printedPresheaves A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = Y
        rw [← SimplexCategory.δ_one_eq_const]
        exact e.src_eq
      · change (printedPresheaves A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = Y
        rw [← SimplexCategory.δ_zero_eq_const]
        exact e.tgt_eq⟩
  let : Small.{u} ((printedPresheaves A).Edge Y Y) :=
    small_of_injective (f := f) fun e e' h ↦ SSet.Edge.ext (congrArg Subtype.val h)
  exact small_of_surjective (f := HomotopyCategory.homMk) fun m ↦ exists_edge_of_homotopyCategory_hom m

private abbrev coneVertex {K P : SSet.{u}} (c : simplicialRightCone K ⟶ P) : P _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)

set_option backward.isDefEq.respectTransparency false in
private theorem colimitCone_vertices_iso {K P : SSet.{u}} [P.Quasicategory]
    (p : K ⟶ P) (c d : simplicialRightCone K ⟶ P)
    (hc : IsColimitDiagram c) (hd : IsColimitDiagram d)
    (hcbase : simplicialRightConeDiagram.app K ≫ c = p)
    (hdbase : simplicialRightConeDiagram.app K ≫ d = p) :
    Nonempty (HomotopyCategory.mk (coneVertex c) ≅ HomotopyCategory.mk (coneVertex d)) := by
  let s := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hcbase⟩
  let t := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hdbase⟩
  have hs : IsInfinityColimit p s := (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa [s] using hc)
  have ht : IsInfinityColimit p t := (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa [t] using hd)
  obtain ⟨hs'⟩ := (SimplicialMap.IsHInitial.of_isInitial hs).isInitial_homotopyCategory
  obtain ⟨ht'⟩ := (SimplicialMap.IsHInitial.of_isInitial ht).isInitial_homotopyCategory
  let π := simplicialUndercategoryProjection p
  have apex (z : (simplicialUndercategory p) _⦋0⦌) :
      π.app (op ⦋0⦌) z = coneVertex (simplicialUndercategoryVertexEquiv p z).val := by
    calc
      _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ π) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = _ := by
        rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
        rfl
  have hsπ : π.app (op ⦋0⦌) s = coneVertex c := by simpa [s] using apex s
  have htπ : π.app (op ⦋0⦌) t = coneVertex d := by simpa [t] using apex t
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hsπ.symm) ≪≫
    (SSet.mapHomotopyCategory π).mapIso (hs'.uniqueUpToIso ht') ≪≫
    eqToIso (congrArg HomotopyCategory.mk htπ)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_small_Yoneda_colimit_family (A : SSet.{u}) (κ : Cardinal.{u}) :
    ∃ (I : Type u) (Y : I → (printedPresheaves A) _⦋0⦌),
      ∀ (K : SSet.{u}) (p : K ⟶ A) (_ : IsKappaSmall K κ)
        (q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ printedPresheaves A),
        IsColimitDiagram q →
        simplicialRightConeDiagram.app _ ≫ q =
          (SSet.uliftFunctor.{u+1,u}).map p ≫ printedYonedaEmbedding A →
        ∃ i, Nonempty (HomotopyCategory.mk (coneVertex q) ≅ HomotopyCategory.mk (Y i)) := by
  let B := Quotient.out κ
  let L := SSet.uliftFunctor.{u+1,u}
  let J := printedYonedaEmbedding A
  let I := {D : YonedaDiagramCode A B // IsKappaSmall D.shape κ}
  have hc (D : I) := by
    let : FunctorToTypes.Small.{u} (L.obj D.val.shape) := fun _ ↦
      inferInstanceAs (Small.{u} (ULift.{u+1} _))
    exact exists_colimitDiagram_functorSpaces (L.map D.val.diagram ≫ J)
  choose c hcbase hccol using hc
  refine ⟨I, fun D ↦ coneVertex (c D), ?_⟩
  intro K p hK q hq hqbase
  have hbound : Cardinal.mk K.N ≤ Cardinal.mk B := by
    rw [Cardinal.mk_out]
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hK).le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hbound
  obtain ⟨D, i, hi⟩ := exists_yonedaDiagramCode p e
  let f := L.map i.hom
  let q' := simplicialRightConeFunctor.map f ≫ q
  have hq' : IsColimitDiagram q' :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso f) q).1 hq
  have hbase : simplicialRightConeDiagram.app _ ≫ q' = L.map D.diagram ≫ J := by
    rw [show q' = simplicialRightConeFunctor.map f ≫ q from rfl, ← Category.assoc,
      ← simplicialRightConeDiagram.naturality f, Category.assoc, hqbase]
    change L.map i.hom ≫ L.map p ≫ J = _
    rw [← Category.assoc, ← L.map_comp, hi]
  have hapex : coneVertex q' = coneVertex q := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map f ≫ q) = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality f]
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rfl
  let d : I := ⟨D, hK.of_mono i.hom⟩
  obtain ⟨j⟩ := colimitCone_vertices_iso _ q' (c d) hq' (hccol d) hbase (hcbase d)
  exact ⟨d, ⟨eqToIso (congrArg HomotopyCategory.mk hapex.symm) ≪≫ j⟩⟩

/-- The full subcategory on the actual compact vertices of the printed presheaf category. -/
abbrev printedCompactPresheaves (A : SSet.{u}) (κ : Cardinal.{v}) : (printedPresheaves A).Subcomplex :=
  fullSubcategory (printedPresheaves A) fun X ↦
    IsSmallKappaCompact.{u+1,v,u} (SSet.const (HomotopyCategory.objEquiv X)) κ

@[simp]
theorem mem_printedCompactPresheaves_vertex (A : SSet.{u}) (κ : Cardinal.{v})
    (X : (printedPresheaves A) _⦋0⦌) :
    X ∈ (printedCompactPresheaves A κ).obj (op ⦋0⦌) ↔
      IsSmallKappaCompact.{u+1,v,u} (SSet.const X) κ :=
  mem_fullSubcategory_obj_zero _ X

private def iso_of_same_retract_idempotent {C : Type*} [Category C] {X X' Y : C}
    (r : Retract X Y) (r' : Retract X' Y) (h : r.r ≫ r.i = r'.r ≫ r'.i) : X ≅ X' where
  hom := r.i ≫ r'.r
  inv := r'.i ≫ r.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc r'.r, ← h]
    simp
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r.r, h]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- A small family meets every isomorphism class of compact printed presheaves.
The index records a small Yoneda diagram and a split idempotent on its colimit. -/
theorem exists_small_compactPrintedPresheaf_representatives (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (I : Type u) (V : I → (printedPresheaves A) _⦋0⦌),
      (∀ i, IsSmallKappaCompact.{u+1,u,u} (SSet.const (V i)) κ) ∧
      ∀ X : (printedPresheaves A) _⦋0⦌, IsSmallKappaCompact.{u+1,u,u} (SSet.const X) κ →
        ∃ i, Nonempty (HomotopyCategory.mk (V i) ≅ HomotopyCategory.mk X) := by
  obtain ⟨J, Y, hY⟩ := exists_small_Yoneda_colimit_family A κ
  let P := printedPresheaves A
  let E (j : J) := {e : HomotopyCategory.mk (Y j) ⟶ HomotopyCategory.mk (Y j) //
    e ≫ e = e ∧ ∃ (X : P _⦋0⦌), IsSmallKappaCompact.{u+1,u,u} (SSet.const X) κ ∧
      ∃ r : Retract (HomotopyCategory.mk X) (HomotopyCategory.mk (Y j)), r.r ≫ r.i = e}
  let (j : J) : Small.{u} (E j) := by
    let := small_printedPresheaf_endomorphisms A (Y j)
    infer_instance
  let C := Σ j, E j
  have hSplit (e : C) := e.2.property.2
  choose V hV r hr using hSplit
  let b : Shrink.{u} C ≃ C := (equivShrink C).symm
  refine ⟨Shrink.{u} C, V ∘ b, fun i ↦ hV (b i), ?_⟩
  intro X hX
  obtain ⟨K, p, q, hK, hq, hp, ⟨rX⟩⟩ :=
    (isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram A X hκ).1 hX
  obtain ⟨j, ⟨e⟩⟩ := hY K p hK q hq hp
  let s := rX.trans (Retract.ofIso e)
  have hIdem : (s.r ≫ s.i) ≫ (s.r ≫ s.i) = s.r ≫ s.i := by simp
  let i : C := ⟨j, s.r ≫ s.i, hIdem, X, hX, s, rfl⟩
  refine ⟨b.symm i, ?_⟩
  change Nonempty (HomotopyCategory.mk (V (b (b.symm i))) ≅ HomotopyCategory.mk X)
  rw [Equiv.apply_symm_apply]
  exact ⟨iso_of_same_retract_idempotent (r i) s (hr i)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem small_fullSubcategory_printedPresheaves (A : SSet.{u})
    {I : Type u} (V : I → (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u}
      (fullSubcategory (printedPresheaves A) (fun X ↦ HomotopyCategory.objEquiv X ∈ Set.range V) :
        SSet.{u+1}) := by
  let P := printedPresheaves A
  let Q : ObjectProperty P.HomotopyCategory := fun X ↦ HomotopyCategory.objEquiv X ∈ Set.range V
  let : Small.{u} (Set.range V) :=
    small_of_surjective (f := fun i ↦ ⟨V i, Set.mem_range_self i⟩) (by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)
  intro d
  let label (z : (fullSubcategory P Q).toSSet.obj d) (k : Fin (d.unop.len + 1)) :
      Set.range V :=
    ⟨vertexAtSimplex z.val k, z.property (SimplexCategory.const ⦋0⦌ d.unop k)⟩
  let S (w : Fin (d.unop.len + 1) → Set.range V) :=
    {z : P.obj d // ∀ k, vertexAtSimplex z k = (w k).val}
  let (w : Fin (d.unop.len + 1) → Set.range V) : Small.{u} (S w) :=
    small_printedPresheaf_simplices_fixed_vertices A d (fun k ↦ (w k).val)
  let f (z : (fullSubcategory P Q).toSSet.obj d) : Σ w, S w := ⟨label z, z.val, fun _ ↦ rfl⟩
  exact small_of_injective (f := f) fun a b h ↦
    Subtype.ext (congrArg (fun t : Σ w, S w ↦ t.2.val) h)

set_option backward.isDefEq.respectTransparency false in
/-- The compact full subcategory has a genuinely small quasicategory model.
The equivalence is induced by the inclusion of chosen compact representatives. -/
theorem exists_small_equivalence_printedCompactPresheaves (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (i : (SSet.uliftFunctor.{u+1,u}).obj D ⟶ (printedCompactPresheaves A κ).toSSet),
      SimplicialMap.IsCategoricalEquivalence i := by
  obtain ⟨I, V, hV, hAll⟩ := exists_small_compactPrintedPresheaf_representatives A hκ
  let P := printedPresheaves A
  let R : ObjectProperty P.HomotopyCategory := fun X ↦ HomotopyCategory.objEquiv X ∈ Set.range V
  let C := (fullSubcategory P R).toSSet
  let Q := printedCompactPresheaves A κ
  let : FunctorToTypes.Small.{u} C := small_fullSubcategory_printedPresheaves A V
  have hle : fullSubcategory P R ≤ Q := by
    intro d x hx a
    obtain ⟨i, hi⟩ := hx a
    exact hi ▸ hV i
  let j : C ⟶ Q.toSSet := Subcomplex.homOfLE hle
  have hj : j ≫ Q.ι = (fullSubcategory P R).ι := Subcomplex.homOfLE_ι hle
  have hff : SimplicialMap.IsFullyFaithful j := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).2
    intro x y
    let g := LeanFormalizations.Quasicategories.rightMappingSpaceMap Q.ι
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
    have : IsIso g := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
    have hcomp : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y ≫ g) := by
      change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap Q.ι
          (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y))
      rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
      exact (congrArg (fun f : C ⟶ P ↦
        IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) hj).mpr
          (isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _)
    let _ := IsIso.of_isIso_comp_right (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y) g
    exact hasSimplicialHomotopyInverse_of_isIso _
  let D : SSet.{u} := FunctorToTypes.shrink.{u} C
  let e := simplicialShrinkLiftIso C
  have hD : D.Quasicategory := (quasicategory_ulift_iff _).1
    (let _ : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
     quasicategory_of_innerFibration e.hom)
  refine ⟨D, hD, e.hom ≫ j, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  refine SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) ?_
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  refine (SimplicialMap.isGeometricEquivalence_iff j).2 ⟨hff, ⟨?_⟩⟩
  intro Z
  let z := HomotopyCategory.objEquiv Z
  obtain ⟨i, ⟨g⟩⟩ := hAll z.val ((mem_printedCompactPresheaves_vertex A κ z.val).1 z.property)
  let x : C _⦋0⦌ := ⟨V i, (mem_fullSubcategory_obj_zero R _).2 (Set.mem_range_self i)⟩
  have hQ : SimplicialMap.IsFullyFaithful Q.ι := isFullyFaithful_fullSubcategory_ι
    (fun W : P.HomotopyCategory ↦ IsSmallKappaCompact.{u+1,u,u} (SSet.const (HomotopyCategory.objEquiv W)) κ)
  obtain ⟨hFull⟩ := hQ.ordinary
  exact ⟨HomotopyCategory.mk x, ⟨hFull.preimageIso g⟩⟩

set_option backward.isDefEq.respectTransparency false in
open DiagramDecomposition PointwiseKanExtension in
/-- Every printed presheaf is the small filtered colimit of compact stages of
its original Yoneda density diagram. The prefix, stages, and indexing nerve
are included in the same decomposition, so the identities hold for the
actual maps. -/
theorem exists_printedCompactPresheaf_presentation (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    let K := printedYonedaDensityIndex A X
    let G := smallSimplicialSubsetDiagram K κ
    let N := nerve (SmallSimplicialSubsets K κ)
    ∃ (Q : simplicialRightCone (decompositionSSet G) ⟶ printedPresheaves A)
      (d : N ⟶ (printedCompactPresheaves A κ).toSSet),
      let c := simplicialRightConeFunctor.map (nerveInclusion G) ≫ Q
      FunctorToTypes.Small.{u} N ∧ HigherToposTheory.IsKappaFiltered N κ ∧
      simplicialRightConeFunctor.map (prefixInclusion G) ≫ Q = printedYonedaDensityCone A X ∧
      IsColimitDiagram c ∧
      simplicialRightConePoint.app N ≫ c = SSet.const X ∧
      d ≫ (printedCompactPresheaves A κ).ι = simplicialRightConeDiagram.app N ≫ c ∧
      ∀ S : SmallSimplicialSubsets K κ,
        let q := coneMap G S ≫ simplicialRightConeDiagram.app _ ≫ Q
        IsColimitDiagram q ∧
        simplicialRightConeDiagram.app S.val.toSSet ≫ q = S.val.ι ≫ printedYonedaDensityDiagram A X ∧
        (simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) (nerveEquiv.symm S) =
          SSet.yonedaEquiv (simplicialRightConePoint.app S.val.toSSet ≫ q) := by
  let K := printedYonedaDensityIndex A X
  let G := smallSimplicialSubsetDiagram K κ
  let N := nerve (SmallSimplicialSubsets K κ)
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  obtain ⟨Q, hQ, hcolStage, hcol⟩ := exists_printedYonedaDensityStageColimit A X hκ
  let c := simplicialRightConeFunctor.map (nerveInclusion G) ≫ Q
  have hpoint {L : SSet.{u+1}} (f : L ⟶ decompositionSSet G) :
      simplicialRightConePoint.app L ≫ simplicialRightConeFunctor.map f =
        simplicialRightConePoint.app (decompositionSSet G) :=
    (simplicialRightConePoint.naturality f).symm.trans (Category.id_comp _)
  have hX : simplicialRightConePoint.app N ≫ c = SSet.const X := by
    have h := congrArg (simplicialRightConePoint.app K ≫ ·) hQ
    rw [← Category.assoc, hpoint, printedYonedaDensityCone_apex] at h
    change simplicialRightConePoint.app N ≫ simplicialRightConeFunctor.map (nerveInclusion G) ≫ Q = _
    rw [← Category.assoc, hpoint, h]
  have hstage (S : SmallSimplicialSubsets K κ) :
      let q := coneMap G S ≫ simplicialRightConeDiagram.app _ ≫ Q
      simplicialRightConeDiagram.app S.val.toSSet ≫ q = S.val.ι ≫ printedYonedaDensityDiagram A X ∧
      (simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) (nerveEquiv.symm S) =
        coneVertex q := by
    constructor
    · change simplicialRightConeDiagram.app (G.obj S).left ≫ coneMap G S ≫
        simplicialRightConeDiagram.app (decompositionSSet G) ≫ Q = _
      have hbase := congrArg (simplicialRightConeDiagram.app K ≫ ·) hQ
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
        printedYonedaDensityCone_diagram] at hbase
      simp only [Functor.id_obj, Functor.id_map] at hbase
      rw [← Category.assoc, ← Category.assoc, simplicialRightConeDiagram_coneMap, Category.assoc,
        Category.assoc, hbase]
      rfl
    · have hbase : simplicialRightConeDiagram.app N ≫ c =
          nerveInclusion G ≫ simplicialRightConeDiagram.app _ ≫ Q := by
        change simplicialRightConeDiagram.app N ≫ simplicialRightConeFunctor.map (nerveInclusion G) ≫ Q = _
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
        rfl
      change (simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) (nerveEquiv.symm S) =
        SSet.yonedaEquiv (simplicialRightConePoint.app (G.obj S).left ≫ coneMap G S ≫
          simplicialRightConeDiagram.app (decompositionSSet G) ≫ Q)
      rw [hbase]
      rw [← Category.assoc (simplicialRightConePoint.app (G.obj S).left) (coneMap G S),
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      change (simplicialRightConeDiagram.app _ ≫ Q).app _ (vertex G S) =
        (simplicialRightConeDiagram.app _ ≫ Q).app _
          ((coneMap G S).app _ (simplicialRightConeVertex _))
      rw [coneMap_vertex]
  let P := printedCompactPresheaves A κ
  let b := simplicialRightConeDiagram.app N ≫ c
  have hb : Subcomplex.range b ≤ P := by
    apply range_le_fullSubcategory_of_vertices
    intro a
    let S : SmallSimplicialSubsets K κ := nerveEquiv a
    let q := coneMap G S ≫ simplicialRightConeDiagram.app _ ≫ Q
    have ha : b.app (op ⦋0⦌) a = coneVertex q := by
      simpa only [b, S, Equiv.symm_apply_apply] using (hstage S).2
    change IsSmallKappaCompact.{u+1,v,u} (SSet.const (b.app (op ⦋0⦌) a)) κ
    rw [ha, isSmallKappaCompact_printedPresheaf_iff A _ hκ]
    exact ⟨S.val.toSSet, (fun d ↦ small_of_injective (f := fun x : S.val.toSSet.obj d ↦
      (x.val : K.obj d)) Subtype.val_injective),
      S.val.ι ≫ linkProjection (printedYonedaEmbedding A) (SSet.const X), q, S.property,
      hcolStage S, by simpa only [Category.assoc] using (hstage S).1, ⟨Retract.refl _⟩⟩
  exact ⟨Q, Subcomplex.lift b hb, small_nerve_smallSimplicialSubsets K κ,
    isKappaFiltered_smallSimplicialSubsets K hκ, hQ, hcol, hX,
    Subcomplex.lift_ι b hb, fun S ↦ ⟨hcolStage S, (hstage S).1, (hstage S).2⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isFullyFaithful_post_fullSubcategory {P E : SSet.{u+1}} [P.Quasicategory]
    (R : ObjectProperty P.HomotopyCategory) :
    SimplicialMap.IsFullyFaithful ((ihom E).map (fullSubcategory P R).ι) := by
  let C := (fullSubcategory P R).toSSet
  let i := (fullSubcategory P R).ι
  let m := (ihom E).map i
  let Q := fullVertexImage m
  let j := toFullVertexImage m
  apply (isCategoricalEquivalence_toFullVertexImage_iff m).1
  have hj : IsIso j := by
    apply isIso_of_yoneda_map_bijective
    intro T
    constructor
    · intro f g h
      apply uncurry_injective
      apply (cancel_mono i).1
      rw [← uncurry_natural_right, ← uncurry_natural_right]
      exact congrArg uncurry (show f ≫ m = g ≫ m by
        simpa only [← toFullVertexImage_ι m, ← Category.assoc] using congrArg (· ≫ Q.ι) h)
    · intro f
      let a := f ≫ Q.ι
      have h : Subcomplex.range (uncurry a) ≤ fullSubcategory P R := by
        apply range_le_fullSubcategory_of_vertices R
        rintro ⟨s, t⟩
        obtain ⟨z, hz⟩ := (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) t).property
        change m.app (op ⦋0⦌) z = a.app (op ⦋0⦌) t at hz
        rw [uncurry_app_vertex, ← hz]
        have he :
            (evalAtVertex s P).app (op ⦋0⦌) (m.app (op ⦋0⦌) z) =
              i.app (op ⦋0⦌) ((evalAtVertex s C).app (op ⦋0⦌) z) := by
          have hn : m ≫ evalAtVertex s P = evalAtVertex s C ≫ i := by
            rw [comp_evalAtVertex, uncurry_ihom_map]
            rfl
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋0⦌)) z
        rw [he]
        exact (mem_fullSubcategory_obj_zero R _).1 ((evalAtVertex s C).app (op ⦋0⦌) z).property
      refine ⟨curry (Subcomplex.lift (uncurry a) h), ?_⟩
      apply (cancel_mono Q.ι).1
      rw [Category.assoc, toFullVertexImage_ι]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (SSet.categoricalEquivalences.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_functionSpaceVertexEquiv {E P : SSet.{u+1}} (s : E _⦋0⦌)
    (f : E ⟶ P) :
    (evalAtVertex s P).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv E P f) =
      f.app (op ⦋0⦌) s := by
  let d := diagramPoint f
  have hd : SSet.functionSpaceVertexEquiv E P f = SSet.yonedaEquiv d := by
    let i := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    change SSet.yonedaEquiv (i.inv ≫ curry' f ≫ 𝟙 _) = _
    refine congrArg (fun k : (Δ[0] : SSet.{u+1}) ⟶ (ihom E).obj P ↦ SSet.yonedaEquiv k) ?_
    simp only [Category.comp_id, curry']
    rw [← curry_natural_left, ← Category.assoc, CartesianMonoidalCategory.rightUnitor_hom,
      CartesianMonoidalCategory.whiskerLeft_fst]
  rw [hd]
  have h := uncurry_app_vertex d s (stdSimplex.obj₀Equiv.symm 0)
  rw [uncurry_curry] at h
  change f.app (op ⦋0⦌) s = _ at h
  have hp : d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv d := by
    have hpt : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u+1})) := by
      apply stdSimplex.obj₀Equiv.injective
      omega
    rw [hpt, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [hp] at h
  exact h.symm

private theorem categoricalEquivalences_of_functionSpaceIsoClass_eq {E P : SSet.{u+1}}
    {f g : E ⟶ P} (h : SSet.functionSpaceIsoClass f = SSet.functionSpaceIsoClass g)
    (hg : SSet.categoricalEquivalences g) : SSet.categoricalEquivalences f := by
  intro T hT
  have hmap : (SSet.hoFunctor ⋙ isomorphismClasses).map ((pre f).app T) =
      (SSet.hoFunctor ⋙ isomorphismClasses).map ((pre g).app T) := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨k, rfl⟩ := SSet.functionSpaceIsoClass_surjective P T z
    rw [SSet.pre_functionSpaceIsoClass, SSet.pre_functionSpaceIsoClass,
      ← SSet.post_functionSpaceIsoClass, h, SSet.post_functionSpaceIsoClass]
  rw [hmap]
  exact hg T

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compact_corestriction_of_extension {A : SSet.{u}} {κ : Cardinal.{v}}
    {E : SSet.{u+1}} (i : E ⟶ (printedCompactPresheaves A κ).toSSet)
    (hi : SimplicialMap.IsCategoricalEquivalence i) (f : E ⟶ printedPresheaves A)
    (h : SSet.functionSpaceIsoClass f = SSet.functionSpaceIsoClass (i ≫ (printedCompactPresheaves A κ).ι)) :
    ∃ g : E ⟶ (printedCompactPresheaves A κ).toSSet,
      g ≫ (printedCompactPresheaves A κ).ι = f ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let Q := printedCompactPresheaves A κ
  let P := printedPresheaves A
  let V := SSet.functionSpaceVertexEquiv E P
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (V f) ≅ HomotopyCategory.mk (V (i ≫ Q.ι))) :=
    Quotient.exact h
  have hf : Subcomplex.range f ≤ Q := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have ex : HomotopyCategory.mk ((evalAtVertex x P).app (op ⦋0⦌) (V f)) ≅
        HomotopyCategory.mk ((evalAtVertex x P).app (op ⦋0⦌) (V (i ≫ Q.ι))) :=
      (SSet.mapHomotopyCategory (evalAtVertex x P)).mapIso e
    rw [show (evalAtVertex x P).app (op ⦋0⦌) (V f) = f.app (op ⦋0⦌) x from
      evalAtVertex_functionSpaceVertexEquiv x f,
      show (evalAtVertex x P).app (op ⦋0⦌) (V (i ≫ Q.ι)) = (i ≫ Q.ι).app (op ⦋0⦌) x from
        evalAtVertex_functionSpaceVertexEquiv x (i ≫ Q.ι)] at ex
    change IsSmallKappaCompact.{u+1,v,u} (SSet.const (f.app (op ⦋0⦌) x)) κ
    exact @isSmallKappaCompact_of_retract.{u+1,v,u} P inferInstance
      (f.app (op ⦋0⦌) x) ((i ≫ Q.ι).app (op ⦋0⦌) x) κ (Retract.ofIso ex)
      ((mem_printedCompactPresheaves_vertex A κ _).1 (i.app (op ⦋0⦌) x).property)
  let g := Subcomplex.lift f hf
  have hg : g ≫ Q.ι = f := Subcomplex.lift_ι f hf
  refine ⟨g, hg, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ ?_⟩
  apply categoricalEquivalences_of_functionSpaceIsoClass_eq _ hi.categoricalEquivalences
  let V' := SSet.functionSpaceVertexEquiv E Q.toSSet
  let m := (ihom E).map Q.ι
  have hm : SimplicialMap.IsFullyFaithful m := isFullyFaithful_post_fullSubcategory _
  obtain ⟨hm'⟩ := hm.ordinary
  let e' : (SSet.mapHomotopyCategory m).obj (HomotopyCategory.mk (V' g)) ≅
      (SSet.mapHomotopyCategory m).obj (HomotopyCategory.mk (V' i)) :=
    eqToIso (congrArg HomotopyCategory.mk ((SSet.functionSpaceVertexEquiv_post g Q.ι).trans
      (congrArg V hg))) ≪≫ e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (SSet.functionSpaceVertexEquiv_post i Q.ι).symm)
  exact Quotient.sound ⟨hm'.preimageIso e'⟩

set_option backward.isDefEq.respectTransparency false in
open DiagramDecomposition in
/-- A fully faithful presentation of the compact subcategory generates the
printed presheaves under small filtered colimits and equivalence. -/
theorem printedCompactPresheaves_generate (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {E : SSet.{u+1}}
    (i : E ⟶ (printedCompactPresheaves A κ).toSSet)
    (hi : SimplicialMap.IsCategoricalEquivalence i) (P : (printedPresheaves A) _⦋0⦌ → Prop)
    (hreplete : ∀ {x y}, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → P x → P y)
    (hclosed : ∀ {I : SSet.{u+1}} [FunctorToTypes.Small.{u} I],
      HigherToposTheory.IsKappaFiltered I κ →
      ∀ c : simplicialRightCone I ⟶ printedPresheaves A, IsColimitDiagram c →
        (∀ a : I _⦋0⦌, P ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) a)) →
        P (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)))
    (hbase : ∀ x : E _⦋0⦌, P ((i ≫ (printedCompactPresheaves A κ).ι).app (op ⦋0⦌) x)) :
    ∀ X, P X := by
  intro X
  let K := printedYonedaDensityIndex A X
  let N := nerve (SmallSimplicialSubsets K κ)
  let G := smallSimplicialSubsetDiagram K κ
  let Q := printedCompactPresheaves A κ
  obtain ⟨q, d, hsmall, hfiltered, _, hc, hX, hd, _⟩ :=
    exists_printedCompactPresheaf_presentation A X hκ
  let c : simplicialRightCone N ⟶ printedPresheaves A :=
    simplicialRightConeFunctor.map (nerveInclusion G) ≫ q
  have hapex : SSet.yonedaEquiv (simplicialRightConePoint.app N ≫ c) = X := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app N ≫
      simplicialRightConeFunctor.map (nerveInclusion G) ≫ q) = X
    rw [hX, SSet.yonedaEquiv_const]
  have hi' : (SSet.mapHomotopyCategory i).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff i).1 hi).2
  let : FunctorToTypes.Small.{u} N := hsmall
  rw [← hapex]
  apply hclosed hfiltered c hc
  intro a
  change P ((simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) a)
  rw [← show d ≫ Q.ι = simplicialRightConeDiagram.app N ≫ c from hd]
  obtain ⟨x, ⟨hx⟩⟩ := hi'.mem_essImage (HomotopyCategory.mk (d.app (op ⦋0⦌) a))
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact hreplete ⟨(SSet.mapHomotopyCategory Q.ι).mapIso hx⟩ (hbase y)

set_option backward.isDefEq.respectTransparency false in
private theorem compactPrintedPresheaf_isKappaCompactVertex (A : SSet.{u}) {κ : Cardinal.{v}}
    (X : (printedPresheaves A) _⦋0⦌)
    (hX : IsSmallKappaCompact.{u+1,v,u} (SSet.const X) κ) :
    IsKappaCompactVertex.{u,v,u+1} κ X := by
  intro I hsmall hI c hc
  let : I.Quasicategory := hI.1
  exact (isColimitDiagram_corepresentingSpaces_iff (SSet.const X) c).1 (hX hI c hc)

set_option backward.isDefEq.respectTransparency false in
/-- A supplied small filtered colimit preserving extension of the compact inclusion
along the literal Ind Yoneda map is a categorical equivalence. The regular cardinal
may lie in an independent universe when the small compact model is given. -/
theorem printedCompactPresheafInd_equivalence (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D : SSet.{u}} [D.Quasicategory]
    (i : (SSet.uliftFunctor.{u+1,u}).obj D ⟶ (printedCompactPresheaves A κ).toSSet)
    (hi : SimplicialMap.IsCategoricalEquivalence i)
    (F : (indObjects D κ).toSSet ⟶ printedPresheaves A)
    (hF : PreservesSmallKappaFilteredColimits.{u+1,v,u} F κ)
    (h : SSet.functionSpaceIsoClass (printedIndYoneda D hκ ≫ F) =
      SSet.functionSpaceIsoClass (i ≫ (printedCompactPresheaves A κ).ι)) :
    SimplicialMap.IsCategoricalEquivalence F := by
  let f := printedIndYoneda D hκ ≫ F
  let Q := printedCompactPresheaves A κ
  obtain ⟨g, hg, he⟩ := exists_compact_corestriction_of_extension i hi f h
  have hfull : SimplicialMap.IsFullyFaithful Q.ι := isFullyFaithful_fullSubcategory_ι _
  have hff : SimplicialMap.IsFullyFaithful f := hg ▸ fullyFaithful_comp _ _
    ((SimplicialMap.isGeometricEquivalence_iff g).1 he).1 hfull
  have hpres (X : (indObjects D κ).toSSet _⦋0⦌) : HasIndYonedaPresentation hκ X := by
    have hX := (mem_indObjects_obj_zero D κ X.val).1 X.property
    exact hasIndYonedaPresentation_of_filteredDensity hκ X
      hX.isKappaFiltered_printedYonedaDensityIndex
  have hc (x : D _⦋0⦌) :
      IsKappaCompactVertex.{u,v,u+1} κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x)) := by
    change IsKappaCompactVertex.{u,v,u+1} κ (f.app (op ⦋0⦌) (ULift.up x))
    rw [← hg]
    apply compactPrintedPresheaf_isKappaCompactVertex
    exact (mem_printedCompactPresheaves_vertex A κ _).1 (g.app (op ⦋0⦌) (ULift.up x)).property
  have hgen : GeneratesUnderSmallKappaFilteredColimits.{u,v,u+1} f κ := by
    rw [← hg]
    exact printedCompactPresheaves_generate A hκ g he
  exact (printedInd_equivalenceCriterion_of_presentations hκ F
    (hasSmallKappaFilteredColimits_printedPresheaves A κ) hF hpres).2.2 ⟨hff, hc, hgen⟩

/-- HTT Proposition 5.3.5.12. The full subcategory of compact printed
presheaves has a small quasicategory model. Every supplied `κ`-continuous
functor extending that model's inclusion along Ind Yoneda is an equivalence. -/
theorem printedPresheafInd (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (D : SSet.{u}) (hD : D.Quasicategory),
      letI := hD
      ∃ i : (SSet.uliftFunctor.{u+1,u}).obj D ⟶ (printedCompactPresheaves A κ).toSSet,
        SimplicialMap.IsCategoricalEquivalence i ∧
        ∀ (F : (indObjects D κ).toSSet ⟶ printedPresheaves A),
          PreservesSmallKappaFilteredColimits.{u+1,u,u} F κ →
          SSet.functionSpaceIsoClass (printedIndYoneda D hκ ≫ F) =
            SSet.functionSpaceIsoClass (i ≫ (printedCompactPresheaves A κ).ι) →
          SimplicialMap.IsCategoricalEquivalence F := by
  obtain ⟨D, hD, i, hi⟩ := exists_small_equivalence_printedCompactPresheaves A hκ
  let : D.Quasicategory := hD
  exact ⟨D, hD, i, hi, fun F hF h ↦ printedCompactPresheafInd_equivalence A hκ i hi F hF h⟩

end

end HigherToposTheory
