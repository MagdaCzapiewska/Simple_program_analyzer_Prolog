% Magdalena Czapiewska 427863

% Reprezentacja stanu systemu:
% Stan systemu to lista. Pierwszym jej elementem jest lista licznikow instrukcji,
% kolejno dla procesow 0, 1, ..., N - 1.
% Kolejne elementy listy reprezentujacej stan
% to pary (nazwa_zmiennej, aktualna_wartosc),
% a jeszcze dalej w liscie znajduja sie pary
% (nazwa_tablicy, lista_wartosci_w_tablicy).
% Przykladowo dla 2 procesow, zmiennej x i tablicy chce
% stan poczatkowy to [[1, 1], (x, 0), (chce, [0, 0])]

:- ensure_loaded(library(lists)).

% verify przyjmuje liczbe procesow i nazwę pliku z programem.
% Sprawdza, czy program jest poprawny (bezpieczny).
% Jesli nie jest, wypisuje niepoprawny przeplot
% i numery procesow, ktore moga wejsc do sekcji

% verify(+N, +ProgramFile)
verify(N, ProgramFile) :-
    ( integer(N), N > 0 ->
        true
    ;
        ( \+ integer(N) ->
            format('Error: parametr ~w powinien byc liczba calkowita > 0~n', [N])
        ;
            format('Error: parametr ~d powinien byc liczba > 0~n', [N])
        ),
        fail
    ),
    ( atom(ProgramFile) ->
        true
    ;
        format('Error: parametr ~w powinien byc nazwa pliku~n', [ProgramFile]),
        fail
    ),
    set_prolog_flag(fileerrors, off),
    ( see(ProgramFile) ->
        read(V),
        read(A),
        read(P),
        seen,
        (V = variables(VariableList), A = arrays(ArrayList),
         P = program(ProgramInstructions) ->
            true
        ;
            format('Error: niepoprawny format programu w pliku ~w~n', [ProgramFile]),
            fail
        )
    ;
        format('Error: brak pliku o nazwie - ~p~n', [ProgramFile]),
        fail
    ),
    set_prolog_flag(fileerrors, on),
    initState([variables(VariableList), arrays(ArrayList),
              program(ProgramInstructions)], N, InitialState),
    (unsafe_path([variables(VariableList), arrays(ArrayList),
                program(ProgramInstructions)], InitialState, N, [], [],
                CriticalProcesses, UnsafePath) ->
        write('Program jest niepoprawny.\n'),
        write('Niepoprawny przeplot:\n'),
        r(UnsafePath, UnsafePathInOrder),
        print_path(UnsafePathInOrder),
        write('Procesy w sekcji: '),
        print_list(CriticalProcesses, 0),
        write('\n')
    ;
        write('Program jest poprawny (bezpieczny).\n')
    ).

% r(+List, -ReversedList)
r(List, ReversedList) :-
    reverse_helper(List, [], ReversedList).

% reverse_helper(+List, +Acc, -ReversedList)
reverse_helper([], Acc, Acc).
reverse_helper([Head|Tail], Acc, ReversedList) :-
    reverse_helper(Tail, [Head|Acc], ReversedList).

% print_path(+Path)
print_path([]).
print_path([(PrId, Counter)|Rest]) :-
    format('   Proces ~w: ~w~n', [PrId, Counter]),
    print_path(Rest).

print_list([], _).
print_list([X|Xs], 0) :-
    !,
    write(X),
    print_list(Xs, 1).

print_list([X|Xs], 1) :-
    !,
    write(', '),
    write(X),
    print_list(Xs, 1).

% unsafe_path sprawdza, czy istnieje taki przeplot,
% ktory prowadzi do sytuacji, gdzie dwa procesy
% sa tuz przed wejsciem do sekcji krytycznej.
% Kluczowa obserwacja polega na tym, ze ilosc
% stanow systemu jest skonczona.
% Przeszukujemy drzewo przeplotow, gdzie
% kazdy wezeł ma N dzieci, z etykietami 0, 1, ..., N-1
% (to jest takie nieskonczone drzewo).
% Kazdemu wezłowi odpowiada jakis stan systemu.
% Idziemy DFS-em po tym drzewie. Jesli trafimy na
% wezeł, ze stan mu przypisany jest rowny ktoremus
% ze stanow na sciezce od korzenia do rozwazanego wezła,
% to wiemy, ze poddrzewo rozwazanego wezła jest zupelnie
% takie samo jak cale drzewo, wiec z jego przeszukiwania
% nic się nowego nie dowiemy, wicc ignorujemy to poddrzewo
% (DFS zachowuje się tak, jakby doszedł do liscia).
% Jesli natomiast natrafimy na wezeł, ktoremu odpowiada
% taki stan, ze istnieja min.2 procesy, ktore sa
% tuz przed sekcja krytyczna, to znalezliśmy niepoprawny
% przeplot (sciezka od korzenia do rozwazanego wezła).
% Jesli przejdziemy całe drzewo (zamieniajac kazdy wezeł
% majacy dzieci na lisc wtedy i tylko wtedy gdy stan mu
% przypisany jest rowny ktoremus ze stanow na sciezce
% od korzenia do niego) i nie znajdziemy po drodze
% sytuacji, gdzie 2 procesy mogą wejsc do sekcji,
% to program jest bezpieczny.
% Nie bedzie zadnej nieskonczonej sciezki, bo liczba
% stanow systemu jest skonczona.

% unsafe_path(+Program, +State, +N, +VisitedStates, +CurrentPath,
%             -CriticalProcesses, -UnsafePath)
unsafe_path(_, State, _, VisitedStates, _, [], []) :-
    member(State, VisitedStates), !, fail.

unsafe_path(Program, State, N, VisitedStates, CurrentPath,
           CriticalProcesses, UnsafePath) :-
    collision_in_critical_section(Program, State, CriticalProcesses) ->
        UnsafePath = CurrentPath
    ;
        extend_path(State, VisitedStates, ExtendedVisitedStates),
        unsafe_path_all_processes(Program, State, 0, N, ExtendedVisitedStates,
                                  CurrentPath, CriticalProcesses, UnsafePath).

% unsafe_path_all_processes(+Program, +State, +StartId, +N, +VisitedStates,
%                           +CurrentPath, -CriticalProcesses, -UnsafePath)
unsafe_path_all_processes(_, _, StartId, N, _, _, _, _) :-
    StartId >= N, !, fail.
unsafe_path_all_processes(Program, State, StartId, N, VisitedStates, CurrentPath,
                          CriticalProcesses, UnsafePath) :-
    StartId < N,
    State = [Counters | _],
    nth0(StartId, Counters, Counter),
    (
        step(Program, State, StartId, NextState),
        unsafe_path(Program, NextState, N, VisitedStates,
                   [(StartId, Counter) | CurrentPath],
                   CriticalProcesses, UnsafePath)
    ;
        NextStartId is StartId + 1,
        unsafe_path_all_processes(Program, State, NextStartId, N, VisitedStates,
                                  CurrentPath, CriticalProcesses, UnsafePath)
    ).

% extend_path(+State, +VisitedStates, -ExtendedVisitedStates)
extend_path(State, VisitedStates, [State | VisitedStates]).

% collision_in_critical_section sprawdza, czy w aktualnym stanie
% istnieją 2 procesy, których wskaźnik instrukcji wskazuje na sekcję

% collision_in_critical_section(+Program, +State, -CriticalProcesses)
collision_in_critical_section([_, _, program(ProgramInstructions)], State,
                              CriticalProcesses) :-
    State = [Counters | _],
    find_critical(Counters, 0, ProgramInstructions, CriticalProcesses),
    length(CriticalProcesses, Length),
    Length > 1.

% find_critical(+Counters, +CurrentPid, +ProgramInstructions, -CriticalProcesses)
find_critical([], _, _, []).
find_critical([Counter|Counters], CurrentPid, ProgramInstructions,
              CriticalProcesses) :-
    nth1(Counter, ProgramInstructions, sekcja),
    !,
    NextPid is CurrentPid + 1,
    CriticalProcesses = [CurrentPid|TempCriticalProcesses],
    find_critical(Counters, NextPid, ProgramInstructions, TempCriticalProcesses).
find_critical([_|Counters], CurrentPid, ProgramInstructions, CriticalProcesses) :-
    NextPid is CurrentPid + 1,
    find_critical(Counters, NextPid, ProgramInstructions, CriticalProcesses).

% Reprezentacja stanu systemu:
% Stan systemu to lista. Pierwszym jej elementem jest lista licznikow instrukcji,
% kolejno dla procesow 0, 1, ..., N - 1.
% Kolejne elementy listy reprezentujacej stan
% to pary (nazwa_zmiennej, aktualna_wartosc),
% a jeszcze dalej w liście znajduja sie pary
% (nazwa_tablicy, lista_wartosci_w_tablicy).

% initState(+Program, +N, -StanPoczatkowy)
initState(Program, N, InitialState) :-
    initializeCounters(N, Counters),
    initializeVariables(Program, Variables),
    initializeArrays(Program, N, Arrays),
    append([Counters], Variables, TempState1),
    append(TempState1, Arrays, InitialState).

% initializeVariables(+Program, -Variables)
initializeVariables([variables(VariableList)|_], InitializedVariables) :-
    initializeVariablesFromList(VariableList, InitializedVariables).

initializeVariablesFromList([], []).
initializeVariablesFromList([Var|Vars], [(Var, 0)|InitializedVars]) :-
    initializeVariablesFromList(Vars, InitializedVars).

% initializeArrays(+Program, +N, -Arrays)
initializeArrays([_, arrays(ArrayList)|_], N, InitializedArrays) :-
    initializeArraysFromList(ArrayList, N, InitializedArrays).

initializeArraysFromList([], _, []).
initializeArraysFromList([Array|Arrays], N, [(Array, ArrayValues)|InitializedArrays]) :-
    initializeOneArray(N, ArrayValues),
    initializeArraysFromList(Arrays, N, InitializedArrays).

initializeOneArray(N, Array) :-
    length(Array, N),
    maplist(=(0), Array).

% initializeCounters(+N, -Counters)
initializeCounters(N, Counters) :-
    length(Counters, N),
    maplist(=(1), Counters).

% step imituje wykonanie jednego kroku przez proces PrId,
% gdy Program to reprezentacja termowa programu,
% a StanWe to aktualny stan systemu

% step(+Program, +StanWe, +PrId, -StanWy)
step([_, _, program(ProgramInstructions)], [Counters | ResztaStanu], PrId,
     [NoweCounters | NowaResztaStanu]) :-
    nth0(PrId, Counters, Licznik, ResztaCounterow),
    nth1(Licznik, ProgramInstructions, Instrukcja),
    wykonaj_instrukcje(Instrukcja, Licznik, PrId, ResztaStanu,
                       NowaResztaStanu, NowyLicznik),
    nth0(PrId, NoweCounters, NowyLicznik, ResztaCounterow).

% wykonaj_instrukcje(+Instrukcja, +Licznik, +PrId, +StanWe, -StanWy, -NowyLicznik)
wykonaj_instrukcje(assign(Zmienna, WyrArytm), Licznik, PrId, StanWe, StanWy,
                   NowyLicznik) :-
    oblicz(WyrArytm, PrId, StanWe, Wartosc),
    zaktualizuj_zmienna(Zmienna, PrId, Wartosc, StanWe, StanWy),
    NowyLicznik is Licznik + 1.

wykonaj_instrukcje(goto(pid), _, PrId, StanWe, StanWy, PrId) :- StanWy = StanWe.
wykonaj_instrukcje(goto(NowyLicznik), _, _, StanWe, StanWy, NowyLicznik) :-
    StanWy = StanWe.

wykonaj_instrukcje(condGoto(WyrLogiczne, pid), Licznik, PrId, StanWe, StanWy,
                   NowyLicznik) :-
    (sprawdz(WyrLogiczne, PrId, StanWe) ->
        NowyLicznik = PrId,
        StanWy = StanWe
    ;
        NowyLicznik is Licznik + 1,
        StanWy = StanWe).
        
wykonaj_instrukcje(condGoto(WyrLogiczne, DocelowyLicznik), Licznik, PrId,
                   StanWe, StanWy, NowyLicznik) :-
    (sprawdz(WyrLogiczne, PrId, StanWe) ->
        NowyLicznik = DocelowyLicznik,
        StanWy = StanWe
    ;
        NowyLicznik is Licznik + 1,
        StanWy = StanWe).

wykonaj_instrukcje(sekcja, Licznik, _, StanWe, StanWy, NowyLicznik) :-
    NowyLicznik is Licznik + 1,
    StanWy = StanWe.
    
% oblicz(+WyrArytm, +PrId, +Stan, -Wartosc)
oblicz(pid, PrId, _, PrId).
oblicz(Liczba, _, _, Liczba) :-
    number(Liczba).

oblicz(Wyr1 + Wyr2, PrId, Stan, Wartosc) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc is Wartosc1 + Wartosc2.

oblicz(Wyr1 - Wyr2, PrId, Stan, Wartosc) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc is Wartosc1 - Wartosc2.

oblicz(Wyr1 * Wyr2, PrId, Stan, Wartosc) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc is Wartosc1 * Wartosc2.

oblicz(Wyr1 / Wyr2, PrId, Stan, Wartosc) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc is Wartosc1 // Wartosc2.
    
oblicz(array(Tablica, IndeksExpr), PrId, Stan, Wartosc) :-
    oblicz(IndeksExpr, PrId, Stan, Indeks),
    get_array_value(Tablica, Indeks, Stan, Wartosc).

oblicz(Zmienna, _, Stan, Wartosc) :-
    get_variable_value(Zmienna, Stan, Wartosc).

% get_variable_value(+Zmienna, +Stan, -Wartosc)
get_variable_value(Zmienna, [(Zmienna, Wartosc) | _], Wartosc).
get_variable_value(Zmienna, [_ | ResztaStanu], Wartosc) :-
    get_variable_value(Zmienna, ResztaStanu, Wartosc).

% get_array_value(+Tablica, +Indeks, +Stan, -Wartosc)
get_array_value(Tablica, Indeks, [(Tablica, TablicaWartosci) | _], Wartosc) :-
    nth0(Indeks, TablicaWartosci, Wartosc).
get_array_value(Tablica, Indeks, [_ | ResztaStanu], Wartosc) :-
    get_array_value(Tablica, Indeks, ResztaStanu, Wartosc).

:- op(700, xfx, <>).

<>(X, Y) :-
    X =\= Y.

% sprawdz(+WyrLogiczne, +PrId, +Stan)
sprawdz(Wyr1 = Wyr2, PrId, Stan) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc1 =:= Wartosc2.

sprawdz(Wyr1 < Wyr2, PrId, Stan) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc1 < Wartosc2.

sprawdz(Wyr1 <> Wyr2, PrId, Stan) :-
    oblicz(Wyr1, PrId, Stan, Wartosc1),
    oblicz(Wyr2, PrId, Stan, Wartosc2),
    Wartosc1 <> Wartosc2.

% zaktualizuj_zmienna(+Zmienna, +PrId, +Wartosc, +StanWe, -StanWy)
zaktualizuj_zmienna(Zmienna, PrId, Wartosc, StanWe, StanWy) :-
    (   Zmienna = array(Tablica, IndeksExpr) ->
        oblicz(IndeksExpr, PrId, StanWe, Indeks),
        aktualizuj_tablice(Tablica, Indeks, Wartosc, StanWe, StanWy)
    ;   aktualizuj_zmienna_bez_tablicy(Zmienna, Wartosc, StanWe, StanWy)
    ).

% aktualizuj_zmienna_bez_tablicy(+Zmienna, +Wartosc, +StanWe, -StanWy)
aktualizuj_zmienna_bez_tablicy(Zmienna, Wartosc, StanWe, StanWy) :-
    (   select((Zmienna, _), StanWe, (Zmienna, Wartosc), StanWy) ->
        true % Zaktualizowano zmienną
    ;   % Zmienna nie istnieje w stanie, dodaj ją
        append(StanWe, [(Zmienna, Wartosc)], StanWy)
    ).

% aktualizuj_tablice(+Tablica, +Indeks, +Wartosc, +StanWe, -StanWy)
aktualizuj_tablice(Tablica, Indeks, Wartosc, StanWe, StanWy) :-
    aktualizuj_jeden_indeks(Tablica, Indeks, Wartosc, StanWe, StanWy).

% aktualizuj_jeden_indeks(+Tablica, +Indeks, +Wartosc, +StanWe, -StanWy)
% Aktualizuje wartość tablicy na danym indeksie
aktualizuj_jeden_indeks(Tablica, Indeks, Wartosc, StanWe, StanWy) :-
    select((Tablica, TablicaWartosci), StanWe, (Tablica, NowaTablicaWartosci), StanWy),
    aktualizuj_indeks_tablicy(Indeks, Wartosc, TablicaWartosci, NowaTablicaWartosci).

% aktualizuj_indeks_tablicy(+Indeks, +Wartosc, +TablicaWartosci, -NowaTablicaWartosci)
% Aktualizuje wartość tablicy na danym indeksie
aktualizuj_indeks_tablicy(Indeks, Wartosc, TablicaWartosci, NowaTablicaWartosci) :-
    nth0(Indeks, TablicaWartosci, _, Pozostale),
    nth0(Indeks, NowaTablicaWartosci, Wartosc, Pozostale).
