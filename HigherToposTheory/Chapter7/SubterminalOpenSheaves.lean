module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Opens classify subterminal sheaves of sets

The sheaf represented by an open is subterminal. Every subterminal object of the
actual Mathlib site-sheaf category is of this form, up to unique isomorphism.
Inverse image along any continuous map takes the sheaf represented by an open to
the sheaf represented by its preimage, as needed for the subterminal part of HTT
Proposition 7.1.5.8.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HigherToposTheory.SubterminalOpenSheaves

variable {X Y : TopCat.{u}}

/-- The universe-lifted representable presheaf of an open satisfies the actual covering-sieve
sheaf condition on the topology of opens. -/
theorem reprOpen_isSheaf (U : Opens X) :
    TopCat.Presheaf.IsSheaf (X := X) (uliftYoneda.{u}.obj U) := by
  change Presheaf.IsSheaf (Opens.grothendieckTopology X) (uliftYoneda.{u}.obj U)
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  intro V S hS a _
  have hVU : V ≤ U := by
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    exact leOfHom (a f hf).down hxW
  refine ⟨⟨homOfLE hVU⟩, ?_, ?_⟩
  · intro W f hf
    apply ULift.ext
    exact @Subsingleton.elim (_ ⟶ _) inferInstance _ _
  · intro a' ha'
    apply ULift.ext
    exact @Subsingleton.elim (_ ⟶ _) inferInstance _ _

/-- The literal representable sheaf of the open, at the universe of the space. -/
def reprOpen (U : Opens X) : TopCat.Sheaf (Type u) X :=
  ⟨uliftYoneda.{u}.obj U, reprOpen_isSheaf U⟩

/-- Yoneda for the representable sheaf on the actual site of opens. -/
def reprOpenHomEquiv (U : Opens X) (F : TopCat.Sheaf (Type u) X) :
    (reprOpen U ⟶ F) ≃ F.obj.obj (op U) :=
  (fullyFaithfulSheafToPresheaf _ _).homEquiv.trans uliftYonedaEquiv

lemma reprOpenHomEquiv_comp {U : Opens X} {F G : TopCat.Sheaf (Type u) X}
    (f : reprOpen U ⟶ F) (g : F ⟶ G) :
    reprOpenHomEquiv U G (f ≫ g) = g.hom.app (op U) (reprOpenHomEquiv U F f) := by
  rfl

/-- A representable open has at most one incoming morphism from every sheaf. -/
theorem reprOpen_isSubterminal (U : Opens X) : IsSubterminal (reprOpen U) := by
  intro F f g
  ext V s
  apply ULift.ext
  exact @Subsingleton.elim (_ ⟶ _) inferInstance _ _

/-- A categorical subterminal sheaf has at most one section on every open. -/
theorem sections_subsingleton {F : TopCat.Sheaf (Type u) X} (hF : IsSubterminal F)
    (U : (Opens X)ᵒᵖ) : Subsingleton (F.obj.obj U) := by
  constructor
  intro a b
  apply (reprOpenHomEquiv U.unop F).symm.injective
  exact hF _ _

/-- The open locus on which the sheaf has a locally existing section. -/
def support (F : TopCat.Sheaf (Type u) X) : Opens X where
  carrier := {x | ∃ U : Opens X, x ∈ U ∧ Nonempty (F.obj.obj (op U))}
  is_open' := by
    apply isOpen_iff_forall_mem_open.2
    rintro x ⟨U, hx, hU⟩
    exact ⟨U, fun y hy => ⟨U, hy, hU⟩, U.isOpen, hx⟩

/-- Local sections of a subterminal glue on every open, by its actual sheaf axiom. -/
theorem nonempty_sections_iff_le_support {F : TopCat.Sheaf (Type u) X}
    (hF : IsSubterminal F) (U : Opens X) :
    Nonempty (F.obj.obj (op U)) ↔ U ≤ support F := by
  refine ⟨fun h x hx => ⟨U, hx, h⟩, fun h => ?_⟩
  let S : Sieve U := {
    arrows := fun V _ => Nonempty (F.obj.obj (op V))
    downward_closed := by
      rintro V W f ⟨s⟩ g
      exact ⟨F.obj.map g.op s⟩ }
  have hS : S ∈ Opens.grothendieckTopology X U := by
    intro x hx
    obtain ⟨V, hxV, ⟨s⟩⟩ := h hx
    refine ⟨V ⊓ U, homOfLE inf_le_right, ?_, hxV, hx⟩
    exact ⟨F.obj.map (homOfLE (show V ⊓ U ≤ V from inf_le_left)).op s⟩
  let a : Presieve.FamilyOfElements F.obj S.arrows := fun _ _ hf => Classical.choice hf
  have ha : a.Compatible := by
    intro V W T f g p q hp hq e
    exact (sections_subsingleton hF (op T)).elim _ _
  obtain ⟨s, _, _⟩ := F.property.isSheafFor S hS a ha
  exact ⟨s⟩

/-- Every categorical subterminal sheaf is isomorphic to the actual open representable
of its support. -/
def isoReprSupport (F : TopCat.Sheaf (Type u) X) (hF : IsSubterminal F) :
    F ≅ reprOpen (support F) where
  hom := ObjectProperty.homMk {
    app U := ↾(fun s => ⟨homOfLE ((nonempty_sections_iff_le_support hF U.unop).1 ⟨s⟩)⟩)
    naturality _ _ _ := by
      ext s
      apply ULift.ext
      exact @Subsingleton.elim (_ ⟶ _) inferInstance _ _ }
  inv := (reprOpenHomEquiv (support F) F).symm
    (Classical.choice ((nonempty_sections_iff_le_support hF (support F)).2 le_rfl))
  hom_inv_id := hF _ _
  inv_hom_id := reprOpen_isSubterminal _ _ _

/-- Maps between two open representables exist exactly for inclusions of the opens. -/
theorem nonempty_hom_reprOpen_iff (U V : Opens X) :
    Nonempty (reprOpen U ⟶ reprOpen V) ↔ U ≤ V := by
  constructor
  · rintro ⟨f⟩
    exact leOfHom (reprOpenHomEquiv U (reprOpen V) f).down
  · intro h
    exact ⟨(reprOpenHomEquiv U (reprOpen V)).symm ⟨homOfLE h⟩⟩

/-- Open representables are isomorphic precisely when their opens agree. -/
theorem nonempty_iso_reprOpen_iff (U V : Opens X) :
    Nonempty (reprOpen U ≅ reprOpen V) ↔ U = V := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm ((nonempty_hom_reprOpen_iff U V).1 ⟨e.hom⟩)
      ((nonempty_hom_reprOpen_iff V U).1 ⟨e.inv⟩)
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The support of the open representable recovers its open. -/
theorem support_reprOpen (U : Opens X) : support (reprOpen U) = U :=
  (nonempty_iso_reprOpen_iff _ _).1 ⟨(isoReprSupport _ (reprOpen_isSubterminal U)).symm⟩

/-- A subterminal sheaf is represented by exactly one open. -/
theorem existsUnique_reprOpen (F : TopCat.Sheaf (Type u) X) (hF : IsSubterminal F) :
    ∃! U : Opens X, Nonempty (F ≅ reprOpen U) := by
  refine ⟨support F, ⟨isoReprSupport F hF⟩, ?_⟩
  rintro U ⟨e⟩
  exact (nonempty_iso_reprOpen_iff _ _).1 ⟨e.symm ≪≫ isoReprSupport F hF⟩

/-- The actual pullback-pushforward adjunction and Yoneda identify morphisms out of the
pullback of an open representable with morphisms out of its inverse-image open. -/
def pullbackReprHomEquiv (f : X ⟶ Y) (U : Opens Y) (G : TopCat.Sheaf (Type u) X) :
    ((TopCat.Sheaf.pullback (Type u) f).obj (reprOpen U) ⟶ G) ≃
      (reprOpen ((Opens.map f).obj U) ⟶ G) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f).homEquiv _ _).trans
    (reprOpenHomEquiv U ((TopCat.Sheaf.pushforward (Type u) f).obj G)) |>.trans
      (reprOpenHomEquiv ((Opens.map f).obj U) G).symm

lemma pullbackReprHomEquiv_comp (f : X ⟶ Y) (U : Opens Y)
    {G H : TopCat.Sheaf (Type u) X}
    (a : (TopCat.Sheaf.pullback (Type u) f).obj (reprOpen U) ⟶ G) (b : G ⟶ H) :
    pullbackReprHomEquiv f U H (a ≫ b) = pullbackReprHomEquiv f U G a ≫ b := by
  apply (reprOpenHomEquiv ((Opens.map f).obj U) H).injective
  rw [reprOpenHomEquiv_comp]
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f
  let push := TopCat.Sheaf.pushforward (Type u) f
  let eG : (reprOpen U ⟶ push.obj G) ≃ G.obj.obj (op ((Opens.map f).obj U)) :=
    reprOpenHomEquiv U (push.obj G)
  let eH : (reprOpen U ⟶ push.obj H) ≃ H.obj.obj (op ((Opens.map f).obj U)) :=
    reprOpenHomEquiv U (push.obj H)
  have hm : eH (adj.homEquiv _ _ (a ≫ b)) = b.hom.app (op ((Opens.map f).obj U))
      (eG (adj.homEquiv _ _ a)) := by
    change reprOpenHomEquiv U (push.obj H) (adj.homEquiv _ _ (a ≫ b)) =
      (push.map b).hom.app (op U) (reprOpenHomEquiv U (push.obj G) (adj.homEquiv _ _ a))
    rw [Adjunction.homEquiv_naturality_right, reprOpenHomEquiv_comp]
  calc
    _ = eH (adj.homEquiv _ _ (a ≫ b)) :=
      (reprOpenHomEquiv ((Opens.map f).obj U) H).apply_symm_apply _
    _ = _ := hm
    _ = _ := congrArg (fun s => b.hom.app (op ((Opens.map f).obj U)) s)
      ((reprOpenHomEquiv ((Opens.map f).obj U) G).apply_symm_apply _).symm

/-- Pullback of the literal representable sheaf along an arbitrary continuous map is
represented by the preimage open. This uses Mathlib's actual inverse image functor. -/
def pullbackReprIso (f : X ⟶ Y) (U : Opens Y) :
    (TopCat.Sheaf.pullback (Type u) f).obj (reprOpen U) ≅ reprOpen ((Opens.map f).obj U) where
  hom := (pullbackReprHomEquiv f U _).symm (𝟙 _)
  inv := pullbackReprHomEquiv f U _ (𝟙 _)
  hom_inv_id := by
    apply (pullbackReprHomEquiv f U _).injective
    rw [pullbackReprHomEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := reprOpen_isSubterminal _ _ _

/-- Inverse image of any subterminal sheaf is represented by the preimage of its support. -/
def pullbackIsoReprSupport (f : X ⟶ Y) (F : TopCat.Sheaf (Type u) Y)
    (hF : IsSubterminal F) :
    (TopCat.Sheaf.pullback (Type u) f).obj F ≅ reprOpen ((Opens.map f).obj (support F)) :=
  (TopCat.Sheaf.pullback (Type u) f).mapIso (isoReprSupport F hF) ≪≫
    pullbackReprIso f (support F)

/-- Inverse image preserves subterminality, by the open representable comparison. -/
theorem pullback_isSubterminal (f : X ⟶ Y) (F : TopCat.Sheaf (Type u) Y)
    (hF : IsSubterminal F) : IsSubterminal ((TopCat.Sheaf.pullback (Type u) f).obj F) := by
  intro Z a b
  let e := pullbackIsoReprSupport f F hF
  apply (cancel_mono e.hom).1
  exact reprOpen_isSubterminal _ _ _

/-- The support of the actual inverse image is the preimage of the support. -/
theorem support_pullback (f : X ⟶ Y) (F : TopCat.Sheaf (Type u) Y)
    (hF : IsSubterminal F) :
    support ((TopCat.Sheaf.pullback (Type u) f).obj F) = (Opens.map f).obj (support F) :=
  (nonempty_iso_reprOpen_iff _ _).1 ⟨(isoReprSupport _ (pullback_isSubterminal f F hF)).symm ≪≫
    pullbackIsoReprSupport f F hF⟩

/-- The subobject of the terminal sheaf determined by an open. -/
def openSubobject (U : Opens X) : Subobject (⊤_ (TopCat.Sheaf (Type u) X)) :=
  letI := (reprOpen_isSubterminal U).mono_terminal_from
  Subobject.mk (terminal.from (reprOpen U))

/-- Inclusion of the corresponding terminal subobjects is exactly inclusion of opens. -/
theorem openSubobject_le_iff (U V : Opens X) : openSubobject U ≤ openSubobject V ↔ U ≤ V := by
  let := (reprOpen_isSubterminal U).mono_terminal_from
  let := (reprOpen_isSubterminal V).mono_terminal_from
  constructor
  · intro h
    exact (nonempty_hom_reprOpen_iff U V).1 ⟨Subobject.ofMkLEMk (terminal.from (reprOpen U)) (terminal.from (reprOpen V)) h⟩
  · intro h
    obtain ⟨a⟩ := (nonempty_hom_reprOpen_iff U V).2 h
    exact Subobject.mk_le_mk_of_comm a (terminalIsTerminal.hom_ext _ _)

/-- A representative of any subobject of the terminal object is subterminal. -/
theorem subobject_isSubterminal (P : Subobject (⊤_ (TopCat.Sheaf (Type u) X))) :
    IsSubterminal (P : TopCat.Sheaf (Type u) X) := by
  intro Z a b
  apply (cancel_mono P.arrow).1
  exact terminalIsTerminal.hom_ext _ _

/-- Every stock subobject of the terminal sheaf arises from an open. -/
theorem openSubobject_surjective :
    Function.Surjective (openSubobject (X := X)) := by
  intro P
  have hP := subobject_isSubterminal P
  refine ⟨support (P : TopCat.Sheaf (Type u) X), ?_⟩
  let := (reprOpen_isSubterminal (support (P : TopCat.Sheaf (Type u) X))).mono_terminal_from
  exact (Subobject.mk_eq_mk_of_comm _ P.arrow
    (isoReprSupport _ hP).symm (terminalIsTerminal.hom_ext _ _)).trans (Subobject.mk_arrow P)

/-- The complete ordered set of subobjects of the terminal sheaf is the lattice of opens. -/
def openSubobjectOrderIso : Opens X ≃o Subobject (⊤_ (TopCat.Sheaf (Type u) X)) where
  toEquiv := Equiv.ofBijective openSubobject
    ⟨fun U V h => le_antisymm ((openSubobject_le_iff U V).1 h.le)
      ((openSubobject_le_iff V U).1 h.ge), openSubobject_surjective⟩
  map_rel_iff' := openSubobject_le_iff _ _

/-- On terminal subobjects, take the actual inverse-image sheaf and its unique map to the
terminal object. -/
def pullbackSubobject (f : X ⟶ Y) (P : Subobject (⊤_ (TopCat.Sheaf (Type u) Y))) :
    Subobject (⊤_ (TopCat.Sheaf (Type u) X)) :=
  letI := (pullback_isSubterminal f _ (subobject_isSubterminal P)).mono_terminal_from
  Subobject.mk (terminal.from ((TopCat.Sheaf.pullback (Type u) f).obj (P : TopCat.Sheaf (Type u) Y)))

/-- This action on actual subterminal sheaves is carried to inverse image of opens by
classification. -/
theorem pullbackSubobject_openSubobject (f : X ⟶ Y) (U : Opens Y) :
    pullbackSubobject f (openSubobject U) = openSubobject ((Opens.map f).obj U) := by
  let P := openSubobject U
  let := (reprOpen_isSubterminal U).mono_terminal_from
  let := (pullback_isSubterminal f _ (subobject_isSubterminal P)).mono_terminal_from
  let := (reprOpen_isSubterminal ((Opens.map f).obj U)).mono_terminal_from
  let e : (P : TopCat.Sheaf (Type u) Y) ≅ reprOpen U := Subobject.underlyingIso (terminal.from _)
  exact Subobject.mk_eq_mk_of_comm _ _
    ((TopCat.Sheaf.pullback (Type u) f).mapIso e ≪≫ pullbackReprIso f U)
    (terminalIsTerminal.hom_ext _ _)

/-- Inverse image defines a monotone map between the actual terminal subobject lattices. -/
theorem pullbackSubobject_monotone (f : X ⟶ Y) : Monotone (pullbackSubobject f) := by
  intro P Q h
  obtain ⟨U, rfl⟩ := openSubobject_surjective P
  obtain ⟨V, rfl⟩ := openSubobject_surjective Q
  rw [pullbackSubobject_openSubobject, pullbackSubobject_openSubobject, openSubobject_le_iff]
  exact leOfHom ((Opens.map f).map (homOfLE ((openSubobject_le_iff U V).1 h)))

end HigherToposTheory.SubterminalOpenSheaves
